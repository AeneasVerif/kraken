/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Solve
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Analyze
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# V2 Prelude WP Proof for `kitten_solve` (`Proofs.Kitten.K2SolvePrelude`)

Certifies the V2 `kitten_solve` prelude (initial `best_st`, trail unassign loop, dead unit-clear
loop, header reset, `incons` check, `fail_cid = -1`, `tick_lim`, unit-assign loop, and initial
`kitten_propagate` with `kitten_record_inconsistent_cid`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Pure `Nat`/`BitVec`, Separation & `FC.Head` Micro-Kit -/

private theorem kp_z64_eq (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    have hx : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]
private theorem kp_addr4 (b : BitVec 64) {x : BitVec 32} {i : Nat} (hi : x.toNat = i) :
    b + x.setWidth 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * i) := by
  subst hi; congr 1; rw [← kp_z64_eq]
  change BitVec.ofNat 64 x.toNat * 4#64 = BitVec.ofNat 64 (4 * x.toNat)
  rw [BitVec.ofNat_mul, BitVec.mul_comm]
private theorem kp_addr1 (b : BitVec 64) {x : BitVec 32} {i : Nat} (hi : x.toNat = i) :
    b + x.setWidth 64 = b + BitVec.ofNat 64 (i8.bytes * i) := by
  subst hi; congr 1; rw [← kp_z64_eq]; exact congrArg (BitVec.ofNat 64) (Nat.one_mul _).symm
private theorem kp_shr1 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem kp_add1 {x : BitVec 32} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx hn)]
private theorem kp_xor1 (x : BitVec 32) : (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  rw [BitVec.toNat_xor]; rfl
private theorem kp_xor1_div2 (x : Nat) : (x ^^^ 1) / 2 = x / 2 := by
  rcases k1_nat_xor1_cases x with ⟨hm, hx⟩ | ⟨hm, hx⟩
  · have hd : 2 * (x / 2) = x := by have h := Nat.div_add_mod x 2; rwa [hm, Nat.add_zero] at h
    calc (x ^^^ 1) / 2 = (2 * (x / 2) + 1) / 2 := by rw [hx, hd]
      _ = x / 2 := by
        rw [Nat.mul_add_div (by decide : 0 < 2), show 1 / 2 = 0 from rfl, Nat.add_zero]
  · have hd : 2 * (x / 2) + 1 = x := by have h := Nat.div_add_mod x 2; rwa [hm] at h
    rw [hx, Nat.sub_eq_of_eq_add hd.symm, Nat.mul_div_right _ (by decide : 0 < 2)]
private theorem kp_xor1_ne (x : Nat) : x ≠ x ^^^ 1 := by
  rcases k1_nat_xor1_cases x with ⟨_, hx⟩ | ⟨hm, hx⟩
  · rw [hx]; exact Nat.ne_of_lt (Nat.lt_succ_self x)
  · have hpos : 0 < x := Nat.pos_of_ne_zero fun h => by rw [h] at hm; exact absurd hm (by decide)
    rw [hx]; exact Nat.ne_of_gt (Nat.sub_lt hpos (by decide))
private theorem kp_eq_or_xor1 {a b : Nat} (h : a / 2 = b / 2) : b = a ∨ b = a ^^^ 1 := by
  have ha := (Nat.div_add_mod a 2).symm; have hb := (Nat.div_add_mod b 2).symm
  rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.mod_lt a (by decide : 0 < 2)) with ha0 | ha1
  · have ha0' : a % 2 = 0 := Nat.lt_one_iff.mp ha0
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.mod_lt b (by decide : 0 < 2)) with hb0 | hb1
    · exact Or.inl (by rw [hb, ha, h, ha0', Nat.lt_one_iff.mp hb0])
    · rcases k1_nat_xor1_cases a with ⟨_, hx⟩ | ⟨hodd, _⟩
      · exact Or.inr (by rw [hb, hx, ha, h, ha0', hb1, Nat.add_zero])
      · exact absurd (ha0'.symm.trans hodd) (by decide)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.mod_lt b (by decide : 0 < 2)) with hb0 | hb1
    · rcases k1_nat_xor1_cases a with ⟨hev, _⟩ | ⟨_, hx⟩
      · exact absurd (ha1.symm.trans hev) (by decide)
      · exact Or.inr (by
          rw [hx, hb, Nat.lt_one_iff.mp hb0, Nat.add_zero, ← h]
          exact (Nat.sub_eq_of_eq_add (ha1 ▸ ha)).symm)
    · exact Or.inl (by rw [hb, ha, h, ha1, hb1])
private theorem kp_ne_2mul {l nv w : Nat} (hl : l < 2 * nv) (hw : nv ≤ w) :
    2 * w ≠ l ∧ 2 * w + 1 ≠ l :=
  have h1 : l < 2 * w := Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hw)
  ⟨Nat.ne_of_gt h1, Nat.ne_of_gt (Nat.lt_trans h1 (Nat.lt_succ_self _))⟩
private theorem kp_le_2nv {a b c : Nat} (ha : a < 2 * b) (hb : b ≤ c) : a < 2 * c :=
  Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left 2 hb)
private theorem kp_u8_ne_sw32 {b : BitVec 8} (hb : b ≠ 0#8) :
    (b.setWidth 32 != ((0#32).setWidth 8).setWidth 32) = true := by
  apply bne_iff_ne.mpr; intro heq; apply hb; apply BitVec.eq_of_toNat_eq
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))] at h; exact h
private theorem kp_u8_eq_sw32 (b : BitVec 8) (c : BitVec 32) :
    (b.setWidth 32 == (c.setWidth 8).setWidth 32) = true ↔ b = c.setWidth 8 := by
  rw [beq_iff_eq]; constructor
  · intro h; apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide)),
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (c.setWidth 8).isLt (by decide))] at h1
    exact h1
  · intro h; rw [h]

private def K2PMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  K2SolveMem E kPtr ks h hp R m
private theorem kp_to_raw {E kPtr ks h hp R m} (hm : K2PMem E kPtr ks h hp R m) :
    (kittenMem E kPtr ks ⋆ (Eq (h.At hp) ⋆ R)) m := by rw [kittenMem_eq_solve]; exact hm
private theorem kp_of_raw {E kPtr ks h hp R m}
    (hm : (kittenMem E kPtr ks ⋆ (Eq (h.At hp) ⋆ R)) m) : K2PMem E kPtr ks h hp R m := by
  change K2SolveMem E kPtr ks h hp R m; rw [← kittenMem_eq_solve]; exact hm

private theorem kp_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)
private theorem kp_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  kp_ld_l (sep_comm P Q ▸ h) hl
private theorem kp_ld_l4 {A B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : ((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) m)
    (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  kp_ld_l h fun h => kp_ld_l h fun h => kp_ld_l h fun h => kp_ld_l h hl
private theorem kp_ld_r4 {A B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m)
    (hl : ∀ {m1}, E m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  kp_ld_r h fun h => kp_ld_r h fun h => kp_ld_r h fun h => kp_ld_r h hl
private theorem kp_ld_arr {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    {i : Nat} {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ h)
private theorem kp_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let ⟨hok, hp'⟩ := hs hp
  ⟨storeOk_frame hm hok, sep_eq_subst hp' (storeMem_frame hm hok v)⟩
private theorem kp_st_r {P Q Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  let ⟨hok, h'⟩ := kp_st_l (sep_comm P Q ▸ h) hs; ⟨hok, sep_comm Q' P ▸ h'⟩
private theorem kp_st_l4 {A A' B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : ((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) m)
    (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ ((((A' ⋆ B) ⋆ C) ⋆ D) ⋆ E) (storeMem m t a v) :=
  kp_st_l h fun h => kp_st_l h fun h => kp_st_l h fun h => kp_st_l h hs
private theorem kp_st_r4 {A B C D E E' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m)
    (hs : ∀ {m1}, E m1 → storeOk m1 t a ∧ E' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ (B ⋆ (C ⋆ (D ⋆ E')))) (storeMem m t a v) :=
  kp_st_r h fun h => kp_st_r h fun h => kp_st_r h fun h => kp_st_r h hs
private theorem kp_st_arr {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    {i : Nat} {m : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ h); ⟨h1, sep_comm _ P ▸ h2⟩
private theorem kp_ld_rest {E kPtr ks h hp R m} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : K2PMem E kPtr ks h hp R m)
    (hl : ∀ {m1}, kittenSolveRest E kPtr ks m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v :=
  kp_ld_r4 hm fun h => kp_ld_r h fun h => kp_ld_r h fun h => kp_ld_l h hl
private theorem kp_hdr_lt25 (ks : KittenState) {i : Nat} (hi : i < 25) :
    i < (kittenHdrWords ks).length :=
  Nat.lt_of_lt_of_le hi (by rw [kittenHdrWords, List.length_append]; exact Nat.le_add_right 25 _)
private theorem kp_ld_hdr {E kPtr ks h hp R m} {i : Nat}
    (hi : i < (kittenHdrWords ks).length) (hm : K2PMem E kPtr ks h hp R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * i)) = some ((kittenHdrWords ks)[i]'hi) :=
  loadVal_array (by decide) hi hm
private theorem kp_st_hdr {E kPtr ks h hp R m} {i : Nat} (v : BitVec 32)
    (hi : i < (kittenHdrWords ks).length) (hm : K2PMem E kPtr ks h hp R m)
    (ks' : KittenState) (h0 : (kittenHdrWords ks).set i v = kittenHdrWords ks')
    (h1 : K2SolveMem E kPtr ks' h hp R =
      (array (t := i32) kPtr (kittenHdrWords ks') ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
              (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
                (Eq (h.At hp) ⋆ (kittenSolveRest E kPtr ks ⋆ R)))))))) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K2PMem E kPtr ks' h hp R (storeMem m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  let ⟨hs1, hs2⟩ := store_array (t := i32) v (by decide) hi hm
  ⟨hs1, by change K2SolveMem _ _ _ _ _ _ _; rw [h1, ← h0]; exact hs2⟩
private theorem kp_ld_vals {E kPtr ks h hp R m} {i : Nat}
    (hi : i < ks.vals.length) (hm : K2PMem E kPtr ks h hp R m) :
    loadVal m i8 (kPtr + BitVec.ofNat 64 (4 * E.oVals) + BitVec.ofNat 64 (i8.bytes * i)) =
      some (ks.vals[i]'hi) := kp_ld_r4 hm fun h => loadVal_array (by decide) hi h
private theorem kp_st_vals {E kPtr ks h hp R m} {i : Nat} (v : BitVec 8)
    (hi : i < ks.vals.length) (hm : K2PMem E kPtr ks h hp R m) :
    storeOk m i8 (kPtr + BitVec.ofNat 64 (4 * E.oVals) + BitVec.ofNat 64 (i8.bytes * i)) ∧
    K2PMem E kPtr { ks with vals := ks.vals.set i v } h hp R
      (storeMem m i8 (kPtr + BitVec.ofNat 64 (4 * E.oVals) + BitVec.ofNat 64 (i8.bytes * i)) v) :=
  kp_st_r4 hm fun h => store_array (t := i8) v (by decide) hi h
private theorem kp_ld_qstamp {E kPtr ks h hp R m} {i : Nat}
    (hi : i < ks.qstampArr.length) (hm : K2PMem E kPtr ks h hp R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oQStamp) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.qstampArr[i]'hi) :=
  kp_ld_rest hm fun h => kp_ld_l4 h fun h => kp_ld_l4 h fun h => kp_ld_l h fun h =>
    kp_ld_l h fun h => kp_ld_arr (by decide) hi h
private theorem kp_ld_trl {E kPtr ks h hp R m} {i : Nat}
    (hi : i < ks.trl.length) (hm : K2PMem E kPtr ks h hp R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oTrl) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.trl[i]'hi) :=
  kp_ld_rest hm fun h => kp_ld_l4 h fun h => kp_ld_l4 h fun h => kp_ld_l h fun h =>
    kp_ld_arr (by decide) hi h
private theorem kp_ld_clOff {E kPtr ks h hp R m} {i : Nat}
    (hi : i < ks.clOff.length) (hm : K2PMem E kPtr ks h hp R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClOff) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.clOff[i]'hi) :=
  kp_ld_rest hm fun h => kp_ld_l4 h fun h => kp_ld_arr (by decide) hi h
private theorem kp_ld_units {E kPtr ks h hp R m} {i : Nat}
    (hi : i < ks.units.length) (hm : K2PMem E kPtr ks h hp R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oUnits) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.units[i]'hi) :=
  kp_ld_rest hm fun h => kp_ld_l h fun h => kp_ld_arr (by decide) hi h
private theorem kp_ld_arena {E kPtr ks h hp R m} {i : Nat}
    (hi : i < ks.arena.length) (hm : K2PMem E kPtr ks h hp R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.arena[i]'hi) := kp_ld_rest hm fun h => kp_ld_arr (by decide) hi h
private theorem kp_st_lvl {E kPtr ks h hp R m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.lvlArr.length) (hm : K2PMem E kPtr ks h hp R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oLvl) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K2PMem E kPtr { ks with lvlArr := ks.lvlArr.set i v } h hp R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oLvl) + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  kp_st_r4 hm fun h => kp_st_r h fun h => kp_st_r h fun h => kp_st_l h fun h =>
    kp_st_l4 h fun h => kp_st_l4 h fun h => kp_st_l4 h fun h =>
      store_array (t := i32) v (by decide) hi h
private theorem kp_st_rsn {E kPtr ks h hp R m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.rsn.length) (hm : K2PMem E kPtr ks h hp R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oRsn) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K2PMem E kPtr { ks with rsn := ks.rsn.set i v } h hp R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oRsn) + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  kp_st_r4 hm fun h => kp_st_r h fun h => kp_st_r h fun h => kp_st_l h fun h =>
    kp_st_l4 h fun h => kp_st_l4 h fun h => kp_st_l4 h fun h => kp_st_arr v (by decide) hi h

section HeadComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem kp_wp_ld32 {base : BitVec 64} {idx : Arg Val i32} {i : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hi : idx.val.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 => .load i32 (.var p3.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load (kp_addr4 base hi) hl hk
private theorem kp_wp_st32 {base : BitVec 64} {idx val : Arg Val i32} {i : Nat} {vv : BitVec 32}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) vv))
    (hi : idx.val.toNat = i) (hv : val.val = vv) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 =>
      .store (t := i32) val (.var p3.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ⟨kp_addr4 base hi ▸ hs.1, hk _ (hv ▸ kp_addr4 base hi ▸ hs.2)⟩
private theorem kp_wp_ld8 {base : BitVec 64} {idx : Arg Val i32} {i : Nat} {v : BitVec 8}
    {k : Val i8 → Expr Val Cont rs}
    (hl : loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) = some v)
    (hi : idx.val.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 => .load i8 (.var p2.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_load (kp_addr1 base hi) hl hk
private theorem kp_wp_st8_zero {base : BitVec 64} {idx : Arg Val i32} {i : Nat}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) ∧
      P (storeMem m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) 0#8))
    (hi : idx.val.toNat = i) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 =>
      .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p3 =>
      .store (t := i8) (.var p3.1) (.var p2.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    ⟨kp_addr1 base hi ▸ hs.1, hk _ (kp_addr1 base hi ▸ hs.2)⟩
private theorem kp_jnz_ult {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem kp_jnz_ugt {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem kp_jnz_uge {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem kp_jnz_ne {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem kp_u8_ne0_true {b : BitVec 8} {e₁ e₂ : Expr Val Cont rs}
    (hb : b ≠ 0#8) (ht : wp Γ Q X e₁ m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p1 =>
      .let_ ⟨.zext 8 32, (.var b, ())⟩ fun p2 =>
      .let_ ⟨.zext 8 32, (.var p1.1, ())⟩ fun p3 =>
      .let_ ⟨.cmp .ne i32 .bool rfl, (.var p2.1, .var p3.1, ())⟩ fun p4 =>
      .jnz (.var p4.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_cmp_ne rfl rfl <| head_wp_jnz (kp_u8_ne_sw32 hb) (fun _ => ht)
      (fun hf => Bool.noConfusion hf)
private theorem kp_u8_sgt0_false {b : BitVec 8} {e₁ e₂ : Expr Val Cont rs}
    (hb : b = 0#8) (hf : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p1 =>
      .let_ ⟨.zext 8 32, (.var b, ())⟩ fun p2 =>
      .let_ ⟨.zext 8 32, (.var p1.1, ())⟩ fun p3 =>
      .let_ ⟨.cmp .sgt i32 .bool rfl, (.var p2.1, .var p3.1, ())⟩ fun p4 =>
      .jnz (.var p4.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_cmp_sgt rfl rfl <|
      head_wp_jnz (vc := false) (by rw [hb]; decide) (fun ht => Bool.noConfusion ht) (fun _ => hf)
private theorem kp_u8_jnz_eq {b : BitVec 8} {c : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (hT : b = c.setWidth 8 → wp Γ Q X e₁ m) (hF : b ≠ c.setWidth 8 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm c, ())⟩ fun p1 =>
      .let_ ⟨.zext 8 32, (.var b, ())⟩ fun p2 =>
      .let_ ⟨.zext 8 32, (.var p1.1, ())⟩ fun p3 =>
      .let_ ⟨.cmp .eq i32 .bool rfl, (.var p2.1, .var p3.1, ())⟩ fun p4 =>
      .jnz (.var p4.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
      (fun ht => hT ((kp_u8_eq_sw32 b c).mp ht))
      (fun hf => hF fun heq => Bool.false_ne_true (hf.symm.trans ((kp_u8_eq_sw32 b c).mpr heq)))

end HeadComb

/-! ## 2. Public Pointer Helpers -/

public theorem k2s_ptr_cloff (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64
        ((32#32 + 12#32 * E.mv32) + (E.mv32 >>> 1) + (E.mc32 <<< 2)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) :=
  k2a_ptr_cloff kPtr hE

public theorem k2s_ptr_clsz (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.ofNat 64 (4 * E.oClOff) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClSz) :=
  k1_ptr_clsz_step kPtr hE

public theorem k2s_ptr_wtail (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.ofNat 64 (4 * E.oClSz) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWTail) :=
  k1_ptr_wtail_step kPtr hE

public theorem k2s_ptr_units (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.ofNat 64 (4 * E.oWTail) + BitVec.setWidth 64 (E.mv32 <<< 1) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oUnits) := by
  rw [← k1_ptr_wtail_step kPtr hE]; exact k1_ptr_units_step kPtr hE

public theorem k2s_ptr_arena (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.ofNat 64 (4 * E.oWTail) + BitVec.setWidth 64 (3#32 * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) :=
  k1_ptr_arena_of_wtail kPtr hE

/-! ## 3. Pure Helpers for Prelude Loops -/

private theorem k2_unit_clause_lits {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {ui : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hui : ui.toNat < (ks.hdrTail[4]?.getD 0#32).toNat) :
    ∃ (hui_u : ui.toNat < ks.units.length)
      (huc_co : (ks.units[ui.toNat]'hui_u).toNat < ks.clOff.length)
      (hoff_ar : (ks.clOff[(ks.units[ui.toNat]'hui_u).toNat]'huc_co).toNat < ks.arena.length),
      let uc := ks.units[ui.toNat]'hui_u
      let u := ks.arena[(ks.clOff[uc.toNat]'huc_co).toNat]'hoff_ar
      uc.toNat < ks.nc.toNat ∧
      kittenClauseLits ks uc.toNat = [u.toNat] ∧
      u.toNat < 2 * ks.nv.toNat ∧
      u.toNat < ks.vals.length := by
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hui_u : ui.toNat < ks.units.length := hsh.units_len ▸ Nat.lt_of_lt_of_le hui hcl.nunits_le
  let uc := ks.units[ui.toNat]'hui_u
  have huok := hcl.units_ok ui.toNat hui
  rw [List.getElem?_eq_getElem hui_u, Option.getD_some] at huok
  have huc_co : uc.toNat < ks.clOff.length := hsh.clOff_len ▸ Nat.lt_of_lt_of_le huok.1 hcl.nc_le
  let off := ks.clOff[uc.toNat]'huc_co
  have hoff_eq : kittenClauseOff ks uc.toNat = off.toNat := by
    unfold kittenClauseOff; rw [List.getElem?_eq_getElem huc_co, Option.getD_some]
  have hwf := hcl.cl_wf uc.toNat huok.1
  have hoff_ar : off.toNat < ks.arena.length := by
    have h1 := hwf.1; rw [hoff_eq, huok.2] at h1
    exact hsh.arena_len ▸ Nat.lt_of_lt_of_le (Nat.lt_of_succ_le h1) hcl.alen_le
  let u := ks.arena[off.toNat]'hoff_ar
  have htk1 : (ks.arena.drop off.toNat).take 1 = [u] := by
    cases hd : ks.arena.drop off.toNat with
    | nil =>
      have hl := congrArg List.length hd; rw [List.length_drop, List.length_nil] at hl
      exact absurd hoff_ar (Nat.not_lt.mpr (Nat.sub_eq_zero_iff_le.mp hl))
    | cons x xs =>
      simp only [List.take]
      have h0 : (ks.arena.drop off.toNat)[0]'(by rw [hd]; exact Nat.zero_lt_succ _) = x := by
        simp only [hd, List.getElem_cons_zero]
      simp only [List.getElem_drop, Nat.add_zero] at h0
      exact congrArg (fun a => [a]) h0.symm
  have hlits : kittenClauseLits ks uc.toNat = [u.toNat] := by
    unfold kittenClauseLits; rw [hoff_eq, huok.2, htk1]; rfl
  have hu_lt : u.toNat < 2 * ks.nv.toNat :=
    hwf.2.1 u.toNat (by rw [hlits]; exact List.mem_singleton_self _)
  exact ⟨hui_u, huc_co, hoff_ar, huok.1, hlits, hu_lt, hsh.vals_len ▸ kp_le_2nv hu_lt hcl.nv_le⟩

private def K2PreL1Inv (E : KittenSub) (ks0 : KittenState) (ti : BitVec 32)
    (vl : List (BitVec 8)) (lv rs : List (BitVec 32)) : Prop :=
  ti.toNat ≤ ks0.trl_end.toNat ∧ vl.length = 2 * E.effV ∧ lv.length = E.effV ∧ rs.length = E.effV ∧
  (∀ l < 2 * ks0.nv.toNat,
    (∃ j < ti.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 = l / 2) → vl[l]? = some 0#8) ∧
  (∀ l < 2 * ks0.nv.toNat,
    (∀ j < ti.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 ≠ l / 2) → vl[l]? = ks0.vals[l]?) ∧
  (∀ v < ks0.nv.toNat,
    (∃ j < ti.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 = v) →
    lv[v]? = some 0#32 ∧ rs[v]? = some 0xFFFFFFFF#32) ∧
  (∀ v < ks0.nv.toNat,
    (∀ j < ti.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 ≠ v) →
    lv[v]? = ks0.lvlArr[v]? ∧ rs[v]? = ks0.rsn[v]?) ∧
  (∀ w, ks0.nv.toNat ≤ w → w < E.effV →
    lv[w]? = ks0.lvlArr[w]? ∧ rs[w]? = ks0.rsn[w]? ∧
    vl[2 * w]? = ks0.vals[2 * w]? ∧ vl[2 * w + 1]? = ks0.vals[2 * w + 1]?)

private theorem k2_pre_l1_step {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 : KittenState}
    {ti : BitVec 32} {vl : List (BitVec 8)} {lv rs : List (BitVec 32)}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (hl1 : K2PreL1Inv E ks0 ti vl lv rs) (hti_lt : ti.toNat < ks0.trl_end.toNat) :
    ∃ (hti_trl : ti.toNat < ks0.trl.length)
      (hlit_vl : (ks0.trl[ti.toNat]'hti_trl).toNat < vl.length),
      let lit := ks0.trl[ti.toNat]'hti_trl
      let v := lit >>> (1 : Nat)
      vl[lit.toNat]'hlit_vl ≠ 0#8 ∧ v.toNat = lit.toNat / 2 ∧ v.toNat < ks0.nv.toNat ∧
      (lit ^^^ 1#32).toNat < 2 * ks0.nv.toNat ∧ (ti + 1#32).toNat = ti.toNat + 1 ∧
      K2PreL1Inv E ks0 (ti + 1#32)
        ((vl.set lit.toNat 0#8).set (lit ^^^ 1#32).toNat 0#8)
        (lv.set v.toNat 0#32) (rs.set v.toNat 0xFFFFFFFF#32) := by
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  obtain ⟨_, hvl_len, hlv_len, hrs_len, hvl_clr, hvl_keep, hvr_clr, hvr_keep, htail⟩ := hl1
  have hnv_le := hcl0.nv_le; have hmE := (kittenSub_effV_bounds hE).2.1
  have hte_eff : ks0.trl_end.toNat ≤ E.effV := Nat.le_trans hinv0.assign.trl_end_le hnv_le
  have hte_l : ks0.trl_end.toNat ≤ ks0.trl.length := hsh0.trl_len ▸ hte_eff
  have hti_trl : ti.toNat < ks0.trl.length := Nat.lt_of_lt_of_le hti_lt hte_l
  let lit := ks0.trl[ti.toNat]'hti_trl
  have hlit_lt : lit.toNat < 2 * ks0.nv.toNat := by
    have h := kitten_mem_trailLits_of_lt hti_lt hte_l
    rw [List.getElem?_eq_getElem hti_trl, Option.getD_some] at h
    exact hinv0.assign.trl_lt _ h
  have hlit_vl : lit.toNat < vl.length := hvl_len ▸ kp_le_2nv hlit_lt hnv_le
  let v := lit >>> (1 : Nat)
  have hnot_prev : ∀ j < ti.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 := by
    intro j hj heq
    have hnd := hinv0.assign.trl_nodup
    unfold kittenTrailLits List.Nodup at hnd
    rw [List.map_map, List.pairwise_iff_getElem] at hnd
    have hlen : ((ks0.trl.take ks0.trl_end.toNat).map ((· / 2) ∘ BitVec.toNat)).length =
        ks0.trl_end.toNat := by simp only [List.length_map, List.length_take, Nat.min_eq_left hte_l]
    have hj_te := Nat.lt_trans hj hti_lt
    have hne := hnd j ti.toNat (by rw [hlen]; exact hj_te) (by rw [hlen]; exact hti_lt) hj
    simp only [List.getElem_map, List.getElem_take, Function.comp_apply] at hne
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj_te hte_l), Option.getD_some] at heq
    exact hne heq
  have hvl_ne : vl[lit.toNat]'hlit_vl ≠ 0#8 := by
    have hnz : ks0.vals[lit.toNat]?.getD 0#8 ≠ 0#8 :=
      (hinv0.assign.vals_nz_iff_trl lit.toNat hlit_lt).mpr
        ⟨ti.toNat, hti_lt, by rw [List.getElem?_eq_getElem hti_trl, Option.getD_some]⟩
    rw [← hvl_keep lit.toNat hlit_lt hnot_prev, List.getElem?_eq_getElem hlit_vl,
      Option.getD_some] at hnz
    exact hnz
  have hv_nat : v.toNat = lit.toNat / 2 := kp_shr1 lit
  have hv_lt : v.toNat < ks0.nv.toNat := hv_nat ▸ Nat.div_lt_of_lt_mul hlit_lt
  have hxor_nat : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := kp_xor1 lit
  have hxor_lt : (lit ^^^ 1#32).toNat < 2 * ks0.nv.toNat := (k1_bv32_xor1_lt hlit_lt).2
  have hti1 : (ti + 1#32).toNat = ti.toNat + 1 :=
    kp_add1 hti_lt (Nat.lt_of_le_of_lt hte_eff (Nat.lt_of_le_of_lt hmE (by decide)))
  have hvl_l1 : (vl.set lit.toNat 0#8).length = 2 * E.effV := by rw [List.length_set, hvl_len]
  have hxor_vl : (lit ^^^ 1#32).toNat < (vl.set lit.toNat 0#8).length :=
    hvl_l1 ▸ kp_le_2nv hxor_lt hnv_le
  refine ⟨hti_trl, hlit_vl, hvl_ne, hv_nat, hv_lt, hxor_lt, hti1,
    hti1 ▸ hti_lt, by rw [List.length_set, hvl_l1], by rw [List.length_set, hlv_len],
    by rw [List.length_set, hrs_len], ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl ⟨j, hj, hjd⟩
    rw [hti1] at hj
    by_cases hjt : j = ti.toNat
    · subst hjt; rw [List.getElem?_eq_getElem hti_trl, Option.getD_some] at hjd
      rcases kp_eq_or_xor1 hjd with rfl | hbx
      · rw [List.getElem?_set_ne (hxor_nat ▸ kp_xor1_ne lit.toNat).symm,
          List.getElem?_set_self hlit_vl]
      · rw [hbx, ← hxor_nat, List.getElem?_set_self hxor_vl]
    · have hj' : j < ti.toNat := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjt
      have hne1 : l ≠ (lit ^^^ 1#32).toNat := fun heq =>
        hnot_prev j hj' (hjd.trans (by rw [heq, hxor_nat, kp_xor1_div2]))
      have hne2 : l ≠ lit.toNat := fun heq => hnot_prev j hj' (hjd.trans (by rw [heq]))
      rw [List.getElem?_set_ne hne1.symm, List.getElem?_set_ne hne2.symm]
      exact hvl_clr l hl ⟨j, hj', hjd⟩
  · intro l hl hno
    have hnot_t : lit.toNat / 2 ≠ l / 2 := by
      have h := hno ti.toNat (hti1 ▸ Nat.lt_succ_self ti.toNat)
      rwa [List.getElem?_eq_getElem hti_trl, Option.getD_some] at h
    have hne1 : l ≠ (lit ^^^ 1#32).toNat := fun heq =>
      hnot_t (by rw [heq, hxor_nat, kp_xor1_div2])
    have hne2 : l ≠ lit.toNat := fun heq => hnot_t (by rw [heq])
    rw [List.getElem?_set_ne hne1.symm, List.getElem?_set_ne hne2.symm]
    exact hvl_keep l hl (fun j hj => hno j (hti1 ▸ Nat.lt_succ_of_lt hj))
  · intro u hu ⟨j, hj, hjd⟩
    rw [hti1] at hj
    by_cases hjt : j = ti.toNat
    · subst hjt; rw [List.getElem?_eq_getElem hti_trl, Option.getD_some] at hjd
      have hu_eq : u = v.toNat := hjd.symm.trans hv_nat.symm; subst hu_eq
      exact ⟨List.getElem?_set_self (hlv_len ▸ Nat.lt_of_lt_of_le hv_lt hnv_le),
        List.getElem?_set_self (hrs_len ▸ Nat.lt_of_lt_of_le hv_lt hnv_le)⟩
    · have hj' : j < ti.toNat := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjt
      have hne : u ≠ v.toNat := fun heq => hnot_prev j hj' (hjd.trans (heq.trans hv_nat))
      rw [List.getElem?_set_ne hne.symm, List.getElem?_set_ne hne.symm]
      exact hvr_clr u hu ⟨j, hj', hjd⟩
  · intro u hu hno
    have hnot_t : lit.toNat / 2 ≠ u := by
      have h := hno ti.toNat (hti1 ▸ Nat.lt_succ_self ti.toNat)
      rwa [List.getElem?_eq_getElem hti_trl, Option.getD_some] at h
    have hne : u ≠ v.toNat := fun heq => hnot_t (hv_nat.symm.trans heq.symm)
    rw [List.getElem?_set_ne hne.symm, List.getElem?_set_ne hne.symm]
    exact hvr_keep u hu (fun j hj => hno j (hti1 ▸ Nat.lt_succ_of_lt hj))
  · intro w hw1 hw2
    obtain ⟨h1, h2, h3, h4⟩ := htail w hw1 hw2
    have hvw : v.toNat ≠ w := Nat.ne_of_lt (Nat.lt_of_lt_of_le hv_lt hw1)
    have hln := kp_ne_2mul hlit_lt hw1; have hxn := kp_ne_2mul hxor_lt hw1
    exact ⟨by rw [List.getElem?_set_ne hvw]; exact h1,
      by rw [List.getElem?_set_ne hvw]; exact h2,
      by rw [List.getElem?_set_ne hxn.1.symm, List.getElem?_set_ne hln.1.symm]; exact h3,
      by rw [List.getElem?_set_ne hxn.2.symm, List.getElem?_set_ne hln.2.symm]; exact h4⟩

private theorem k2_pre_l1_exit {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 : KittenState}
    {vl : List (BitVec 8)} {lv rs : List (BitVec 32)}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (hl1 : K2PreL1Inv E ks0 ks0.trl_end vl lv rs) :
    ks0.unass + ks0.trl_end = ks0.nv ∧
    (∀ l < 2 * ks0.nv.toNat, vl[l]? = some 0#8) ∧
    (∀ v < ks0.nv.toNat, lv[v]?.getD 0#32 = 0#32) ∧
    (∀ v < ks0.nv.toNat, rs[v]?.getD 0#32 = 0xFFFFFFFF#32) := by
  obtain ⟨_, _, _, _, hvl_clr, hvl_keep, hvr_clr, hvr_keep, _⟩ := hl1
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  have hmE := (kittenSub_effV_bounds hE).2.1; have hnv_le := hcl0.nv_le
  have hunass_eq : ks0.unass + ks0.trl_end = ks0.nv := BitVec.eq_of_toNat_eq <| by
    have hu := hinv0.assign.unass_eq
    rw [BitVec.toNat_add,
      Nat.mod_eq_of_lt (hu ▸ Nat.lt_of_le_of_lt hnv_le (Nat.lt_of_le_of_lt hmE (by decide)))]
    exact hu
  have hvl_all : ∀ l < 2 * ks0.nv.toNat, vl[l]? = some 0#8 := fun l hl => by
    by_cases hnz : ks0.vals[l]?.getD 0#8 = 0#8
    · by_cases hex : ∃ j < ks0.trl_end.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 = l / 2
      · exact hvl_clr l hl hex
      · rw [hvl_keep l hl fun j hj heq => hex ⟨j, hj, heq⟩]
        have hl_s : l < ks0.vals.length := hsh0.vals_len ▸ kp_le_2nv hl hnv_le
        rw [List.getElem?_eq_getElem hl_s, Option.getD_some] at hnz
        rw [List.getElem?_eq_getElem hl_s, hnz]
    · exact hvl_clr l hl ((hinv0.assign.vals_nz_iff_trl l hl).mp hnz)
  have hvr_all : ∀ v < ks0.nv.toNat,
      lv[v]?.getD 0#32 = 0#32 ∧ rs[v]?.getD 0#32 = 0xFFFFFFFF#32 := fun v hv => by
    by_cases hex : ∃ j < ks0.trl_end.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 = v
    · obtain ⟨h1, h2⟩ := hvr_clr v hv hex; rw [h1, h2]; exact ⟨rfl, rfl⟩
    · have hno : ∀ j < ks0.trl_end.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 ≠ v :=
        fun j hj heq => hex ⟨j, hj, heq⟩
      have h0 : ks0.vals[2 * v]?.getD 0#8 = 0#8 :=
        Classical.byContradiction fun hnz => by
          obtain ⟨j, hj, hjd⟩ := (hinv0.assign.vals_nz_iff_trl (2 * v)
            (Nat.mul_lt_mul_of_pos_left hv (by decide))).mp hnz
          rw [Nat.mul_div_right v (by decide : 0 < 2)] at hjd; exact hno j hj hjd
      obtain ⟨h1, h2⟩ := hvr_keep v hv hno
      rw [h1, h2]; exact hinv0.assign.unass_lvl_zero v hv h0
  exact ⟨hunass_eq, hvl_all, fun v hv => (hvr_all v hv).1, fun v hv => (hvr_all v hv).2⟩

/-! ## 4. Reusable AST Definitions for Prelude Loops -/

c0_subexpr_slice! k2PreLoop1Sub from kitten_solve_body at
  [to_jnz, jnzF, to_group, body 0, to_group] cut [raw afterLoop1 at [body 0, to_jnz, jnzF]]
c0_subexpr_slice! k2PreLoop2Sub from kitten_solve_body at
  [to_jnz, jnzF, to_group, body 0, to_group, body 0, to_jnz, jnzF, to_group]
  cut [raw afterLoop2 at [body 0, to_jnz, jnzF]]
private c0_subexpr! k2PreLoop3Root from kitten_solve_body at
  [to_jnz, jnzF, to_group, body 0, to_group, body 0, to_jnz, jnzF, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_group]
c0_subexpr_slice! k2PreLoop3Sub from k2PreLoop3Root at []
  cut [afterLoop3 at [body 0, to_jnz, jnzF]]
c0_subexpr! k2PreRecInconsSub from k2PreLoop3Root at [body 0, to_jnz, jnzF, to_jnz, jnzT]

public noncomputable abbrev k2PreLoop1Expr (E : KittenSub) (kPtr : BitVec 64)
    (te best_v0 best_st0 : BitVec 32)
    (afterLoop1 : Tup Val [i32, i32, i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  k2PreLoop1Sub kPtr (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
    (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
    (kPtr + BitVec.ofNat 64 (4 * E.oVals)) best_v0 best_st0 te afterLoop1

public noncomputable abbrev k2PreLoop2Expr (E : KittenSub) (kPtr : BitVec 64)
    (nunits bv0 bs0 : BitVec 32)
    (afterLoop2 : Tup Val [i32, i32, i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  k2PreLoop2Sub kPtr (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
    (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) (kPtr + BitVec.ofNat 64 (4 * E.oVals))
    (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) (kPtr + BitVec.ofNat 64 (4 * E.oUnits))
    (kPtr + BitVec.ofNat 64 (4 * E.oArena)) bv0 bs0 nunits afterLoop2

public noncomputable abbrev k2PreRecInconsExpr (kPtr : BitVec 64) (cid : BitVec 32) :
    Expr Val Cont [i64] :=
  k2PreRecInconsSub kPtr cid

public noncomputable abbrev k2PreLoop3Expr (E : KittenSub) (kPtr : BitVec 64)
    (nunits : BitVec 32) (afterLoop3 : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  k2PreLoop3Sub kPtr (kPtr + BitVec.ofNat 64 (4 * E.oVals)) (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
    (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) (kPtr + BitVec.ofNat 64 (4 * E.oArena))
    nunits afterLoop3

/-! ## 5. Prelude Loop 1, Loop 2, RecIncons, & Loop 3 WP Lemmas -/

private theorem k2_pre_loop1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {best_v0 best_st0 : BitVec 32}
    {m0 : Mem 64} {afterLoop1 : Tup Val [i32, i32, i32] → Expr Val Cont [i64]}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (hm0 : K2PMem E kPtr ks0 h hp Rtail m0)
    (hAfter : ∀ (bv bs : BitVec 32) (vl : List (BitVec 8)) (lv rs : List (BitVec 32))
      (m1 : Mem 64), K2PreL1Inv E ks0 ks0.trl_end vl lv rs →
      K2PMem E kPtr { ks0 with vals := vl, lvlArr := lv, rsn := rs, unass := ks0.nv }
        h hp Rtail m1 → wp Γ Q X (afterLoop1 (bv, bs, ks0.trl_end, ())) m1) :
    wp Γ Q X (k2PreLoop1Expr E kPtr ks0.trl_end best_v0 best_st0 afterLoop1) m0 := by
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  let St := BitVec 32 × BitVec 32 × BitVec 32 ×
    List (BitVec 8) × List (BitVec 32) × List (BitVec 32)
  refine wp_while_state (ts := [i32, i32, i32]) (α := St)
    (fun st => (st.1, st.2.1, st.2.2.1, ()))
    (fun st => ks0.trl_end.toNat - st.2.2.1.toNat)
    (fun st m_s => K2PreL1Inv E ks0 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2 ∧
      K2PMem E kPtr
        { ks0 with
          vals := st.2.2.2.1, lvlArr := st.2.2.2.2.1, rsn := st.2.2.2.2.2,
          unass := ks0.unass + st.2.2.1 } h hp Rtail m_s) ?_ ?_
  · intro J hJ
    refine wp_jump_state (proj := fun st : St => (st.1, st.2.1, st.2.2.1, ()))
      (best_v0, best_st0, 0#32, ks0.vals, ks0.lvlArr, ks0.rsn) rfl
      (hJ _ m0 ⟨⟨Nat.zero_le _, hsh0.vals_len, hsh0.lvlArr_len, hsh0.rsn_len,
        fun _ _ ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _), fun _ _ _ => rfl,
        fun _ _ ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _), fun _ _ _ => ⟨rfl, rfl⟩,
        fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩, by simpa only [BitVec.add_zero] using hm0⟩)
  · rintro J ⟨bv, bs, ti, vl, lv, rs⟩ m_s ⟨hl1, hm_s⟩ ih
    rw [Blocks.get_here]; dsimp only at hl1 hm_s ⊢
    refine kp_jnz_ult (fun hti_lt => ?_) (fun hge => ?_)
    · let ksCur : KittenState :=
        { ks0 with vals := vl, lvlArr := lv, rsn := rs, unass := ks0.unass + ti }
      obtain ⟨hti_trl, hlit_vl, hvl_ne, _, hv_lt, hxor_lt, hti1, hl1'⟩ :=
        k2_pre_l1_step hE hinv0 hmv0 hl1 hti_lt
      let lit := ks0.trl[ti.toNat]'hti_trl
      let v := lit >>> (1 : Nat)
      have hv_eff : v.toNat < E.effV := Nat.lt_of_lt_of_le hv_lt hcl0.nv_le
      have hv_qs : v.toNat < ks0.qstampArr.length := hsh0.qstampArr_len ▸ hv_eff
      have hxor_vl : (lit ^^^ 1#32).toNat < (vl.set lit.toNat 0#8).length := by
        rw [List.length_set, hl1.2.1]; exact kp_le_2nv hxor_lt hcl0.nv_le
      have hv_lv : v.toNat < lv.length := hl1.2.2.1 ▸ hv_eff
      have hv_rs : v.toNat < rs.length := hl1.2.2.2.1 ▸ hv_eff
      refine kp_wp_ld32 (kp_ld_trl (ks := ksCur) hti_trl hm_s) rfl <|
        head_wp_lshr_imm rfl rfl <| head_wp_add rfl rfl <|
        wp_unroll_group fun J1 hJ1 =>
        kp_wp_ld8 (kp_ld_vals (ks := ksCur) hlit_vl hm_s) rfl <|
        kp_u8_ne0_true hvl_ne <|
        kp_wp_st8_zero (kp_st_vals (ks := ksCur) 0#8 hlit_vl hm_s) rfl fun m1 hm1 =>
        head_wp_xor rfl rfl <|
        kp_wp_st8_zero (kp_st_vals 0#8 hxor_vl hm1) rfl fun m2 hm2 =>
        kp_wp_st32 (kp_st_lvl 0#32 hv_lv hm2) rfl rfl fun m3 hm3 =>
        kp_wp_st32 (kp_st_rsn 0xFFFFFFFF#32 hv_rs hm3) rfl rfl fun m4 hm4 =>
        head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        kp_wp_ld32 (kp_ld_hdr (kp_hdr_lt25 _ (by decide)) hm4) rfl <|
        head_wp_add rfl rfl <| ?_
      let ksNext : KittenState :=
        { ks0 with
          vals := (vl.set lit.toNat 0#8).set (lit ^^^ 1#32).toNat 0#8,
          lvlArr := lv.set v.toNat 0#32, rsn := rs.set v.toNat 0xFFFFFFFF#32,
          unass := ks0.unass + (ti + 1#32) }
      have hst5 := kp_st_hdr (i := 5) (ks0.unass + ti + 1#32) (kp_hdr_lt25 _ (by decide)) hm4
        ksNext (by change (kittenHdrWords _).set 5 _ = _
                   rw [k2_solve_hdr_set_unass, BitVec.add_assoc]; rfl) rfl
      refine ⟨kp_addr4 kPtr (x := 5#32) rfl ▸ hst5.1, ?_⟩
      have hm5 : K2PMem E kPtr ksNext h hp Rtail _ := kp_addr4 kPtr (x := 5#32) rfl ▸ hst5.2
      exact wp_unroll_group fun J2 hJ2 =>
        kp_wp_ld32 (kp_ld_qstamp (ks := ksNext) hv_qs hm5) rfl <|
        kp_jnz_ugt
          (fun _ => kp_wp_ld32 (kp_ld_qstamp (ks := ksNext) hv_qs hm5) rfl <|
            head_wp_jump rfl rfl <| hJ2 _ _ <| head_wp_jump rfl rfl <|
            hJ1 _ _ <| head_wp_jump rfl rfl <|
            ih (v, ks0.qstampArr[v.toNat]'hv_qs, ti + 1#32, _, _, _) _
              (by dsimp only; rw [hti1]; exact Nat.sub_lt_sub_left hti_lt (Nat.lt_succ_self _))
              ⟨hl1', hm5⟩)
          (fun _ => head_wp_jump rfl rfl <| hJ2 _ _ <| head_wp_jump rfl rfl <|
            hJ1 _ _ <| head_wp_jump rfl rfl <|
            ih (bv, bs, ti + 1#32, _, _, _) _
              (by dsimp only; rw [hti1]; exact Nat.sub_lt_sub_left hti_lt (Nat.lt_succ_self _))
              ⟨hl1', hm5⟩)
    · have hti_eq : ti = ks0.trl_end := BitVec.eq_of_toNat_eq (Nat.le_antisymm hl1.1 hge)
      subst hti_eq; rw [(k2_pre_l1_exit hE hinv0 hmv0 hl1).1] at hm_s
      exact hAfter bv bs vl lv rs m_s hl1 hm_s

private theorem k2_pre_loop2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 : KittenState} {kPtr : BitVec 64}
    {vl : List (BitVec 8)} {lv rs : List (BitVec 32)}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {bv0 bs0 : BitVec 32}
    {m0 : Mem 64} {afterLoop2 : Tup Val [i32, i32, i32] → Expr Val Cont [i64]}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (hvl_len : vl.length = 2 * E.effV) (hvl0 : ∀ l < 2 * ks0.nv.toNat, vl[l]? = some 0#8)
    (hm0 : K2PMem E kPtr { ks0 with vals := vl, lvlArr := lv, rsn := rs, unass := ks0.nv }
      h hp Rtail m0)
    (hAfter : ∀ (bv bs ui : BitVec 32) (m1 : Mem 64),
      K2PMem E kPtr { ks0 with vals := vl, lvlArr := lv, rsn := rs, unass := ks0.nv }
        h hp Rtail m1 → wp Γ Q X (afterLoop2 (bv, bs, ui, ())) m1) :
    wp Γ Q X (k2PreLoop2Expr E kPtr (ks0.hdrTail[4]?.getD 0#32) bv0 bs0 afterLoop2) m0 := by
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  let ks1 : KittenState := { ks0 with vals := vl, lvlArr := lv, rsn := rs, unass := ks0.nv }
  let nunits := ks0.hdrTail[4]?.getD 0#32
  refine wp_while_state (ts := [i32, i32, i32]) (α := BitVec 32 × BitVec 32 × BitVec 32)
    (fun st => (st.1, st.2.1, st.2.2, ())) (fun st => nunits.toNat - st.2.2.toNat)
    (fun st m_s => st.2.2.toNat ≤ nunits.toNat ∧ K2PMem E kPtr ks1 h hp Rtail m_s) ?_ ?_
  · intro J hJ
    exact wp_jump_state (proj := fun st : BitVec 32 × BitVec 32 × BitVec 32 =>
      (st.1, st.2.1, st.2.2, ())) (bv0, bs0, 0#32) rfl (hJ _ m0 ⟨Nat.zero_le _, hm0⟩)
  · rintro J ⟨bv, bs, ui⟩ m_s ⟨hui_le, hm_s⟩ ih
    rw [Blocks.get_here]; dsimp only at hui_le hm_s ⊢
    refine kp_jnz_ult (fun hui_lt => ?_) (fun _ => hAfter bv bs ui m_s hm_s)
    change ui.toNat < nunits.toNat at hui_lt
    have hmE := (kittenSub_effV_bounds hE).2.1
    have hui1 : (ui + 1#32).toNat = ui.toNat + 1 :=
      kp_add1 hui_lt (Nat.lt_of_le_of_lt hcl0.nunits_le (Nat.lt_of_le_of_lt hmE (by decide)))
    obtain ⟨hui_u, huc_co, hoff_ar, _, _, hu_lt, _⟩ := k2_unit_clause_lits hE hinv0 hmv0 hui_lt
    let uLit := ks0.arena[(ks0.clOff[(ks0.units[ui.toNat]'hui_u).toNat]'huc_co).toNat]'hoff_ar
    have hu_vl : uLit.toNat < vl.length := hvl_len ▸ kp_le_2nv hu_lt hcl0.nv_le
    have hu_val0 : vl[uLit.toNat]'hu_vl = 0#8 := by
      have hget := hvl0 uLit.toNat hu_lt; rw [List.getElem?_eq_getElem hu_vl] at hget
      exact Option.some.inj hget
    exact kp_wp_ld32 (kp_ld_units (ks := ks1) hui_u hm_s) rfl <|
      head_wp_add rfl rfl <|
      kp_wp_ld32 (kp_ld_clOff (ks := ks1) huc_co hm_s) rfl <|
      kp_wp_ld32 (kp_ld_arena (ks := ks1) hoff_ar hm_s) rfl <|
      head_wp_lshr_imm rfl rfl <|
      wp_unroll_group fun J1 hJ1 =>
      kp_wp_ld8 (kp_ld_vals (ks := ks1) hu_vl hm_s) rfl <|
      kp_u8_sgt0_false hu_val0 <|
      head_wp_jump rfl rfl <| hJ1 _ _ <| head_wp_jump rfl rfl <|
      ih (bv, bs, ui + 1#32) m_s
        (by dsimp only; rw [hui1]; exact Nat.sub_lt_sub_left hui_lt (Nat.lt_succ_self _))
        ⟨by dsimp only; rw [hui1]; exact hui_lt, hm_s⟩

private theorem k2_pre_rec_incons_finish {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRecIncons : Γ.Has "kitten_record_inconsistent_cid" kittenRecordInconsistentCidSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 ks : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {cid : BitVec 32} {m : Mem 64}
    (hE : E.Valid)
    (hfin : ∀ (r fuel' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      fuel'.toNat ≤ h.fuel.toNat → K2SolveFrame E.cap ks0 ks' →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64) →
      (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
      K2SolveMem E kPtr ks' { h with fuel := fuel' } hp Rtail m' → Q (r, ()) m')
    (hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32))
    (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32) (hsync : KittenTrailSynced ks)
    (hlvl0 : ks.lvl = 0#32) (hframe : K2SolveFrame E.cap ks0 ks)
    (hcid_lt : cid.toNat < ks.nc.toNat)
    (hcid_fals : ∀ l ∈ kittenClauseLits ks cid.toNat, ks.vals[l]? = some 2#8)
    (hm : K2PMem E kPtr ks h hp Rtail m) :
    wp Γ Q X (k2PreRecInconsExpr kPtr cid) m := by
  have huns := kitten_conflict_unsat_lvl0 hinv hlvl0 hcid_lt hcid_fals
  dsimp only [k2PreRecInconsExpr, k2PreRecInconsSub]
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hRecIncons
  refine ⟨E, P, ks, Eq (h.At hp) ⋆ Rtail,
    hE, hinv, hsync, hmv, hlvl0, Or.inr hcid_lt, fun _ => hcid_fals, kp_to_raw hm,
    fun fcid ks1 m1 hinv1 hsync1 htail1 hnv1 _ hna1 has1 _ hneq1 hfcid1 hm1 => ?_⟩
  have hmv1 : ks1.max_v = E.mv32 := htail1.2.1.trans hmv
  have hsh1 := kittenInv_shapes_at hE hinv1 hmv1
  have hkh1 : (kittenHdrWords ks1).length = 32 := kittenHdrWords_length hsh1.hdrTail_len
  let ks1a : KittenState := { ks1 with hdrTail := ks1.hdrTail.set 1 fcid }
  have hst26 := kp_st_hdr (i := 26) fcid (by rw [hkh1]; decide) (kp_of_raw hm1) ks1a rfl rfl
  refine ⟨hst26.1, ?_⟩
  let ks1b : KittenState := { ks1a with incons := 1#32 }
  let ks2 : KittenState := { ks1b with status := 20#32 }
  exact kp_wp_st32 (kp_st_hdr (i := 6) 1#32 (kp_hdr_lt25 ks1a (by decide)) hst26.2 ks1b rfl rfl)
      rfl rfl fun m2 hm2 =>
    kp_wp_st32 (kp_st_hdr (i := 18) 20#32 (kp_hdr_lt25 ks1b (by decide)) hm2 ks2 rfl rfl)
      rfl rfl fun m3 hm3 =>
    head_wp_ret rfl <|
      hfin 20#64 h.fuel ks2 m3
        (kittenSetStatus_preserves_inv
          (kittenSetIncons_preserves_inv (k2_inv_set_fail_cid hinv1 hfcid1) huns) 20#32)
        hmv1 (kittenTrailSynced_cast hsync1) (Nat.le_refl _)
        (K2SolveFrame.trans hframe
          ⟨hnv1, kittenTailEq_trans htail1
            (kittenTailEq_trans (k2_tailEq_set_fail_cid fcid) (k2_tailEq_set_hdr _ _ _ _ _)),
           hna1, has1, hneq1⟩)
        (Or.inr (Or.inr rfl)) (fun h0 => absurd h0 hno_inc) (fun _ β hP _ => huns β hP) hm3

private theorem k2_pre_loop3_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRecIncons : Γ.Has "kitten_record_inconsistent_cid" kittenRecordInconsistentCidSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 ks2 : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    {afterLoop3 : Expr Val Cont [i64]}
    (hE : E.Valid)
    (hfin : ∀ (r fuel' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      fuel'.toNat ≤ h.fuel.toNat → K2SolveFrame E.cap ks0 ks' →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64) →
      (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
      K2SolveMem E kPtr ks' { h with fuel := fuel' } hp Rtail m' → Q (r, ()) m')
    (hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32))
    (hinv2 : KittenInv E.cap P ks2) (hmv2 : ks2.max_v = E.mv32) (hsync2 : KittenTrailSynced ks2)
    (hlvl2 : ks2.lvl = 0#32) (hframe2 : K2SolveFrame E.cap ks0 ks2)
    (hnu2 : (ks0.hdrTail[4]?.getD 0#32).toNat ≤ (ks2.hdrTail[4]?.getD 0#32).toNat)
    (hm0 : K2PMem E kPtr ks2 h hp Rtail m0)
    (hAfter : ∀ (ks3 : KittenState) (m3 : Mem 64),
      KittenInv E.cap P ks3 → ks3.max_v = E.mv32 → KittenTrailSynced ks3 →
      ks3.lvl = 0#32 → K2SolveFrame E.cap ks0 ks3 → K2PMem E kPtr ks3 h hp Rtail m3 →
      wp Γ Q X afterLoop3 m3) :
    wp Γ Q X (k2PreLoop3Expr E kPtr (ks0.hdrTail[4]?.getD 0#32) afterLoop3) m0 := by
  let nunits := ks0.hdrTail[4]?.getD 0#32
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × KittenState)
    (fun st => (st.1, ())) (fun st => nunits.toNat - st.1.toNat)
    (fun st m_s => st.1.toNat ≤ nunits.toNat ∧ KittenInv E.cap P st.2 ∧
      st.2.max_v = E.mv32 ∧ KittenTrailSynced st.2 ∧ st.2.lvl = 0#32 ∧
      K2SolveFrame E.cap ks0 st.2 ∧ nunits.toNat ≤ (st.2.hdrTail[4]?.getD 0#32).toNat ∧
      K2PMem E kPtr st.2 h hp Rtail m_s) ?_ ?_
  · intro J hJ
    exact wp_jump_state (proj := fun st : BitVec 32 × KittenState => (st.1, ())) (0#32, ks2) rfl
      (hJ _ m0 ⟨Nat.zero_le _, hinv2, hmv2, hsync2, hlvl2, hframe2, hnu2, hm0⟩)
  · rintro J ⟨ui, ks⟩ m_s ⟨hui_le, hinv, hmv, hsync, hlvl0, hframe, hnu, hm_s⟩ ih
    rw [Blocks.get_here]; dsimp only at hui_le hinv hmv hsync hlvl0 hframe hnu hm_s ⊢
    have hsh := kittenInv_shapes_at hE hinv hmv
    have hcl := kittenInv_clauses_at hE hinv hmv
    refine kp_jnz_ult (fun hui_lt => ?_)
      (fun _ => hAfter ks m_s hinv hmv hsync hlvl0 hframe hm_s)
    change ui.toNat < nunits.toNat at hui_lt
    have hui_lt' : ui.toNat < (ks.hdrTail[4]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hui_lt hnu
    have hmE := (kittenSub_effV_bounds hE).2.1
    have hui1 : (ui + 1#32).toNat = ui.toNat + 1 :=
      kp_add1 hui_lt (Nat.lt_of_le_of_lt (Nat.le_trans hnu hcl.nunits_le)
        (Nat.lt_of_le_of_lt hmE (by decide)))
    obtain ⟨hui_u, huc_co, hoff_ar, huc_lt, huc_lits, hu_lt, hu_vl⟩ :=
      k2_unit_clause_lits hE hinv hmv hui_lt'
    let uc := ks.units[ui.toNat]'hui_u
    let uLit := ks.arena[(ks.clOff[uc.toNat]'huc_co).toNat]'hoff_ar
    refine kp_wp_ld32 (kp_ld_units hui_u hm_s) rfl <|
      head_wp_add rfl rfl <|
      kp_wp_ld32 (kp_ld_clOff huc_co hm_s) rfl <|
      kp_wp_ld32 (kp_ld_arena hoff_ar hm_s) rfl <|
      kp_wp_ld8 (kp_ld_vals hu_vl hm_s) rfl <|
      kp_u8_jnz_eq
        (fun _ => head_wp_jump rfl rfl <|
          ih (ui + 1#32, ks) m_s
            (by dsimp only; rw [hui1]; exact Nat.sub_lt_sub_left hui_lt (Nat.lt_succ_self _))
            ⟨by dsimp only; rw [hui1]; exact hui_lt, hinv, hmv, hsync, hlvl0, hframe, hnu, hm_s⟩)
        (fun hne1 => kp_u8_jnz_eq
          (fun hv2 =>
            k2_pre_rec_incons_finish hRecIncons hE hfin hno_inc hinv hmv hsync hlvl0 hframe
              huc_lt (fun l hl => by
                rw [huc_lits] at hl
                have heq := List.mem_singleton.mp hl
                subst heq; rw [List.getElem?_eq_getElem hu_vl, hv2]; rfl) hm_s)
          (fun hne2 => ?_))
    have hv0 : ks.vals[uLit.toNat]? = some 0#8 := by
      have hdom := hinv.assign.vals_dom _ hu_lt
      rw [List.getElem?_eq_getElem hu_vl, Option.getD_some] at hdom
      rcases hdom with h0 | h1 | h2
      · rw [List.getElem?_eq_getElem hu_vl, h0]
      · exact absurd h1 hne1
      · exact absurd h2 hne2
    have hte_lt := kitten_trl_end_lt_of_unassigned hsh hcl.nv_le hinv.assign hu_lt
      (by change ks.vals[uLit.toNat]?.getD 0#8 = 0#8; rw [hv0]; rfl)
    have huc_ne : uc ≠ 0xFFFFFFFF#32 := fun heq => by
      have hlt : uc.toNat < 32768 :=
        Nat.lt_of_lt_of_le huc_lt (Nat.le_trans hcl.nc_le (kittenSub_maxCl_bounds hE).2)
      rw [heq] at hlt; exact absurd hlt (by decide)
    apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hAssign
    refine ⟨E, P, ks, Eq (h.At hp) ⋆ Rtail,
      hE, hinv, hsync, hmv, hu_lt, hte_lt, hv0,
      fun _ hff => absurd hff huc_ne,
      fun hpos _ => by rw [hlvl0] at hpos; exact absurd hpos (by decide),
      Or.inr ⟨huc_lt,
        fun x hx => by rw [huc_lits] at hx; exact Or.inl (List.mem_singleton.mp hx),
        by rw [huc_lits]; exact List.mem_singleton_self _⟩,
      kp_to_raw hm_s, fun ks' mA hpost_a hmA => ?_⟩
    have hmv' : ks'.max_v = E.mv32 := hpost_a.tail.2.1.trans hmv
    have hframe' : K2SolveFrame E.cap ks0 ks' :=
      K2SolveFrame.trans hframe
        ⟨hpost_a.nv_eq, hpost_a.tail, hpost_a.nassump_eq, hpost_a.assump_eq, hpost_a.neq_eq⟩
    exact head_wp_jump rfl rfl <|
      ih (ui + 1#32, ks') mA
        (by dsimp only; rw [hui1]; exact Nat.sub_lt_sub_left hui_lt (Nat.lt_succ_self _))
        ⟨by dsimp only; rw [hui1]; exact hui_lt, hpost_a.inv, hmv', hpost_a.sync,
         hpost_a.lvl_eq.trans hlvl0, hframe', Nat.le_trans hnu hpost_a.nunits_ge, kp_of_raw hmA⟩

/-! ## 6. Complete V2 Prelude WP -/

/-- Complete V2 prelude WP proof for `kitten_solve` (from `best_v = k[K6H_QSEARCH]` through
initial `kitten_propagate`). -/
public theorem k2_solve_v2_prelude_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRecIncons : Γ.Has "kitten_record_inconsistent_cid" kittenRecordInconsistentCidSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 : KittenState} {kPtr tick_lim : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {m : Mem 64}
    {afterPrelude : Tup Val [i32] → Tup Val [i32] → Expr Val Cont [i64]}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (hfin : ∀ (r fuel' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      fuel'.toNat ≤ h.fuel.toNat → K2SolveFrame E.cap ks0 ks' →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64) →
      (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
      K2SolveMem E kPtr ks' { h with fuel := fuel' } hp Rtail m' → Q (r, ()) m')
    (hm0 : K2SolveMem E kPtr ks0 h hp Rtail m)
    (hAfter : ∀ (tlim confl_p : BitVec 32) (ks_p : KittenState) (m_p : Mem 64),
      ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32) →
      (kittenHdrWords ks_p).length = 32 →
      confl_p = 0xFFFFFFFF#32 →
      K2SolveFrame E.cap ks0 ks_p →
      K2SolveLoopInv E.cap P ks0 ks_p 0xFFFFFFFF#32 →
      K2SolveMem E kPtr ks_p h hp Rtail m_p →
      wp Γ Q X (afterPrelude (tlim, ()) (confl_p, ())) m_p) :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
         (fun _ => Blocks.cons (fun p_95 =>
           Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 4, ()) }
             fun p_96 =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var p_96.fst, Arg.imm 4, ()) } fun p_97 =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var kPtr, Arg.var p_97.fst, ()) } fun p_98 =>
           Expr.load i32 (Arg.var p_98.fst) fun ld_99 =>
           k2PreLoop1Expr E kPtr ld_99 ks0.qsearch p_95.fst fun p_101 =>
             Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) }
               fun p_152 =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var p_152.fst, Arg.imm 4, ()) } fun p_153 =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var kPtr, Arg.var p_153.fst, ()) } fun p_154 =>
             Expr.load i32 (Arg.var p_154.fst) fun ld_155 =>
             k2PreLoop2Expr E kPtr ld_155 p_101.fst p_101.snd.fst fun p_157 =>
               Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 9, ()) }
                 fun p_216 =>
               Expr.let_
                 { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p_216.fst, Arg.imm 4, ()) } fun p_217 =>
               Expr.let_
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var kPtr, Arg.var p_217.fst, ()) } fun p_218 =>
               Expr.store (t := i32) (Arg.var p_157.fst) (Arg.var p_218.fst)
                 (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 4, ()) }
                   fun p_219 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p_219.fst, Arg.imm 4, ()) } fun p_220 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var kPtr, Arg.var p_220.fst, ()) } fun p_221 =>
                 Expr.store (t := i32) (Arg.imm 0) (Arg.var p_221.fst)
                   (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 3, ()) }
                     fun p_222 =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p_222.fst, Arg.imm 4, ()) } fun p_223 =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var kPtr, Arg.var p_223.fst, ()) } fun p_224 =>
                   Expr.store (t := i32) (Arg.imm 0) (Arg.var p_224.fst)
                     (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 2, ()) }
                       fun p_225 =>
                     Expr.let_
                       { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p_225.fst, Arg.imm 4, ()) } fun p_226 =>
                     Expr.let_
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var kPtr, Arg.var p_226.fst, ()) } fun p_227 =>
                     Expr.store (t := i32) (Arg.imm 0) (Arg.var p_227.fst)
                       (Expr.let_
                         { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) }
                         fun p_228 =>
                       Expr.let_
                         { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var p_228.fst, Arg.imm 4, ()) } fun p_229 =>
                       Expr.let_
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var kPtr, Arg.var p_229.fst, ()) } fun p_230 =>
                       Expr.store (t := i32) (Arg.imm 0) (Arg.var p_230.fst)
                         (Expr.let_
                           { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 6, ()) }
                           fun p_231 =>
                         Expr.let_
                           { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var p_231.fst, Arg.imm 4, ()) } fun p_232 =>
                         Expr.let_
                           { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var kPtr, Arg.var p_232.fst, ()) } fun p_233 =>
                         Expr.load i32 (Arg.var p_233.fst) fun ld_234 =>
                         Expr.let_
                           { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                             args := (Arg.var ld_234, Arg.imm 0, ()) } fun p_235 =>
                         Expr.jnz (Arg.var p_235.fst)
                           (Expr.let_
                             { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) }
                             fun p_236 =>
                           Expr.let_
                             { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var p_236.fst, Arg.imm 4, ()) } fun p_237 =>
                           Expr.let_
                             { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var kPtr, Arg.var p_237.fst, ()) } fun p_238 =>
                           Expr.store (t := i32) (Arg.imm 20) (Arg.var p_238.fst)
                             (Expr.ret (Arg.imm 20, ())))
                           (Expr.let_
                             { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 26, ()) }
                             fun p_239 =>
                           Expr.let_
                             { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var p_239.fst, Arg.imm 4, ()) } fun p_240 =>
                           Expr.let_
                             { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var kPtr, Arg.var p_240.fst, ()) } fun p_241 =>
                           Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_241.fst)
                             (Expr.let_
                               { sig := [i32], code := OpCode.zext 32 64,
                                 args := (Arg.imm 11, ()) } fun p_242 =>
                             Expr.let_
                               { sig := [i64, i64], code := OpCode.mul i64,
                                 args := (Arg.var p_242.fst, Arg.imm 4, ()) } fun p_243 =>
                             Expr.let_
                               { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var kPtr, Arg.var p_243.fst, ()) } fun p_244 =>
                             Expr.load i32 (Arg.var p_244.fst) fun ld_245 =>
                             Expr.let_
                               { sig := [i32], code := OpCode.zext 32 64,
                                 args := (Arg.var ld_245, ()) } fun p_246 =>
                             Expr.let_
                               { sig := [i64, i64], code := OpCode.sub i64,
                                 args := (Arg.imm 4294967295, Arg.var p_246.fst, ()) } fun p_247 =>
                             Expr.group (sig := [[i32]])
                               (fun _ => Blocks.cons (fun p_249 =>
                                 Expr.let_
                                   { sig := [i32], code := OpCode.zext 32 64,
                                     args := (Arg.imm 12, ()) } fun p_250 =>
                                 Expr.let_
                                   { sig := [i64, i64], code := OpCode.mul i64,
                                     args := (Arg.var p_250.fst, Arg.imm 4, ()) } fun p_251 =>
                                 Expr.let_
                                   { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var kPtr, Arg.var p_251.fst, ()) } fun p_252 =>
                                 Expr.store (t := i32) (Arg.var p_249.fst) (Arg.var p_252.fst)
                                   (k2PreLoop3Expr E kPtr ld_155
                                     (Expr.call (as := [i64]) (bs := [i32])
                                       "kitten_propagate" (Arg.var kPtr, ()) fun p_291 =>
                                     Expr.let_
                                       { sig := [i32, i32],
                                         code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                         args := (Arg.var p_291.fst, Arg.imm 4294967295, ()) }
                                       fun p_292 =>
                                     Expr.jnz (Arg.var p_292.fst)
                                       (k2PreRecInconsExpr kPtr p_291.fst)
                                       (afterPrelude p_249 p_291)))) Blocks.nil)
                               fun Js_539 =>
                               Expr.let_
                                 { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                                   args := (Arg.var tick_lim, Arg.var p_247.fst, ()) } fun p_540 =>
                               Expr.jnz (Arg.var p_540.fst)
                                 (Expr.jump Js_539.fst (Arg.imm 4294967295, ()))
                                 (Expr.let_
                                   { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var p_246.fst, Arg.var tick_lim, ()) }
                                   fun p_541 =>
                                 Expr.let_
                                   { sig := [i64], code := OpCode.trunc 64 32,
                                     args := (Arg.var p_541.fst, ()) } fun p_542 =>
                                 Expr.jump Js_539.fst (Arg.var p_542.fst, ())))))))))) Blocks.nil)
         fun Js_545 =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
             args := (Arg.var ks0.qsearch, Arg.var ks0.nv, ()) } fun p_546 =>
         Expr.jnz (Arg.var p_546.fst)
           (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ks0.qsearch, ()) }
             fun p_547 =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var p_547.fst, Arg.imm 4, ()) } fun p_548 =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)),
                 Arg.var p_548.fst, ()) } fun p_549 =>
           Expr.load i32 (Arg.var p_549.fst) fun ld_550 =>
           Expr.jump Js_545.fst (Arg.var ld_550, ()))
           (Expr.jump Js_545.fst (Arg.imm 0, ()))) m := by
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  have hm0p : K2PMem E kPtr ks0 h hp Rtail m := hm0
  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
    (fun st => (st, ())) (fun _ => True) ?_ (fun _ hJ =>
      kp_jnz_ult
        (fun hlt => kp_wp_ld32
          (kp_ld_qstamp (hsh0.qstampArr_len ▸ Nat.lt_of_lt_of_le hlt hcl0.nv_le) hm0p) rfl <|
            head_wp_jump rfl rfl (hJ _ trivial))
        (fun _ => head_wp_jump rfl rfl (hJ _ trivial)))
  rintro _ bs0 _
  rw [Blocks.get_here]
  refine kp_wp_ld32 (kp_ld_hdr (kp_hdr_lt25 ks0 (by decide)) hm0p) rfl ?_
  refine k2_pre_loop1_wp hE hinv0 hmv0 hm0p fun bv1 bs1 vl lv rs m1 hl1 hm1 => ?_
  obtain ⟨_, hvl0, hlv0, hrs0⟩ := k2_pre_l1_exit hE hinv0 hmv0 hl1
  let ks1 : KittenState := { ks0 with vals := vl, lvlArr := lv, rsn := rs, unass := ks0.nv }
  have hkh1 : (kittenHdrWords ks1).length = 32 := kittenHdrWords_length hsh0.hdrTail_len
  have hnu_eq : (kittenHdrWords ks1)[29]'(by rw [hkh1]; decide) = ks0.hdrTail[4]?.getD 0#32 := by
    have h4 : 4 < ks0.hdrTail.length := by rw [hsh0.hdrTail_len]; decide
    rw [List.getElem?_eq_getElem h4, Option.getD_some]; rfl
  refine kp_wp_ld32 (kp_ld_hdr (ks := ks1) (i := 29) (by rw [hkh1]; decide) hm1) rfl ?_
  rw [hnu_eq]
  refine k2_pre_loop2_wp hE hinv0 hmv0 hl1.2.1 hvl0 hm1 fun bv2 _ _ m2 hm2 => ?_
  let ks_a : KittenState := { ks1 with qsearch := bv2 }
  let ks_b : KittenState := { ks_a with trl_end := 0#32 }
  let ks_c : KittenState := { ks_b with prop := 0#32 }
  let ks_d : KittenState := { ks_c with lvl := 0#32 }
  let ks_r : KittenState :=
    { ks0 with
      lvl := 0#32, prop := 0#32, trl_end := 0#32, unass := ks0.nv,
      qsearch := bv2, status := 0#32, vals := vl, lvlArr := lv, rsn := rs }
  obtain ⟨hinv_r, hsync_r, hframe_r⟩ := k2_solve_unass_all_inv (best_v := bv2)
    hE hinv0 hmv0 hl1.2.1 hl1.2.2.1 hl1.2.2.2.1
    (fun l hl => by rw [hvl0 l hl]; rfl) hlv0 hrs0 hl1.2.2.2.2.2.2.2.2
  refine kp_wp_st32 (kp_st_hdr (i := 9) bv2 (kp_hdr_lt25 ks1 (by decide)) hm2 ks_a rfl rfl) rfl rfl
    fun m3 hm3 =>
    kp_wp_st32 (kp_st_hdr (i := 4) 0#32 (kp_hdr_lt25 ks_a (by decide)) hm3 ks_b rfl rfl) rfl rfl
      fun m4 hm4 =>
    kp_wp_st32 (kp_st_hdr (i := 3) 0#32 (kp_hdr_lt25 ks_b (by decide)) hm4 ks_c rfl rfl) rfl rfl
      fun m5 hm5 =>
    kp_wp_st32 (kp_st_hdr (i := 2) 0#32 (kp_hdr_lt25 ks_c (by decide)) hm5 ks_d rfl rfl) rfl rfl
      fun m6 hm6 =>
    kp_wp_st32 (kp_st_hdr (i := 18) 0#32 (kp_hdr_lt25 ks_d (by decide)) hm6 ks_r rfl rfl) rfl rfl
      fun m7 hm7 =>
    kp_wp_ld32 (kp_ld_hdr (kp_hdr_lt25 ks_r (by decide)) hm7) rfl <|
    kp_jnz_ne
      (fun hinc =>
        kp_wp_st32 (kp_st_hdr (i := 18) 20#32 (kp_hdr_lt25 ks_r (by decide)) hm7
          { ks_r with status := 20#32 } rfl rfl) rfl rfl fun m8 hm8 =>
        head_wp_ret rfl <|
          hfin 20#64 h.fuel { ks_r with status := 20#32 } m8
            (kittenSetStatus_preserves_inv hinv_r 20#32) hmv0
            (kittenTrailSynced_cast hsync_r) (Nat.le_refl _)
            (K2SolveFrame.trans hframe_r ⟨rfl, k2_tailEq_set_hdr _ _ _ _ _, rfl, rfl, rfl⟩)
            (Or.inr (Or.inr rfl)) (fun _ => rfl)
            (fun _ β hP _ => hinv_r.clauses.incons_ok hinc β hP) hm8)
      (fun hinc0 => ?_)
  have hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32) := fun ⟨_, hi⟩ => hi hinc0
  let ks_f : KittenState := { ks_r with hdrTail := ks_r.hdrTail.set 1 0xFFFFFFFF#32 }
  have hinv_f : KittenInv E.cap P ks_f := k2_inv_set_fail_cid hinv_r (Or.inl rfl)
  have hsync_f : KittenTrailSynced ks_f := kittenTrailSynced_cast hsync_r
  have hframe_f : K2SolveFrame E.cap ks0 ks_f :=
    K2SolveFrame.trans hframe_r ⟨rfl, k2_tailEq_set_fail_cid 0xFFFFFFFF#32, rfl, rfl, rfl⟩
  have hkh_r : (kittenHdrWords ks_r).length = 32 := kittenHdrWords_length hsh0.hdrTail_len
  have hnu_f : ks_f.hdrTail[4]?.getD 0#32 = ks0.hdrTail[4]?.getD 0#32 := by
    dsimp only [ks_f, ks_r]; rw [List.getElem?_set_ne (by decide)]
  refine kp_wp_st32 (kp_st_hdr (i := 26) 0xFFFFFFFF#32 (by rw [hkh_r]; decide) hm7 ks_f rfl rfl)
      rfl rfl fun m8 hm8 =>
    kp_wp_ld32 (kp_ld_hdr (kp_hdr_lt25 ks_f (by decide)) hm8) rfl <|
    head_wp_zext rfl (by decide) <| head_wp_sub rfl rfl <|
    wp_join_state_pure (ts := [i32]) (α := BitVec 32)
      (fun tlim => (tlim, ())) (fun _ => True) ?_ (fun _ hJ =>
        kp_jnz_uge
          (fun _ => head_wp_jump rfl rfl (hJ _ trivial))
          (fun _ => head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
            head_wp_jump rfl rfl (hJ _ trivial)))
  rintro _ tlim _
  rw [Blocks.get_here]
  let ks_t : KittenState := { ks_f with tick_lim := tlim }
  refine kp_wp_st32 (kp_st_hdr (i := 12) tlim (kp_hdr_lt25 ks_f (by decide)) hm8 ks_t rfl rfl)
      rfl rfl fun m9 hm9 => ?_
  refine k2_pre_loop3_wp hRecIncons hAssign hE hfin hno_inc
    (k2_inv_set_tick_lim hinv_f tlim) hmv0 (kittenTrailSynced_cast hsync_f) rfl
    (K2SolveFrame.trans hframe_f ⟨rfl, k2_tailEq_set_hdr _ _ _ _ _, rfl, rfl, rfl⟩)
    (by rw [hnu_f]; exact Nat.le_refl _) hm9
    fun ks3 m3 hinv3 hmv3 hsync3 hlvl3 hframe3 hm3 => ?_
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hProp
  refine ⟨E, P, ks3, Eq (h.At hp) ⋆ Rtail, ⟨hE, hinv3, hmv3, hsync3⟩, kp_to_raw hm3,
    fun confl_p ks_p m_p hpost_p hm_p => ?_⟩
  have hmv_p : ks_p.max_v = E.mv32 := hpost_p.tail.2.1.trans hmv3
  have hsh_p := kittenInv_shapes_at hE hpost_p.inv hmv_p
  have hkh_p : (kittenHdrWords ks_p).length = 32 := kittenHdrWords_length hsh_p.hdrTail_len
  have hframe_p : K2SolveFrame E.cap ks0 ks_p :=
    K2SolveFrame.trans hframe3
      ⟨hpost_p.pres.nv, hpost_p.tail, hpost_p.pres.nassump, hpost_p.pres.assump, hpost_p.pres.neq⟩
  exact kp_jnz_ne
    (fun hc_ne =>
      let ⟨hc_lt, hc_fals⟩ := hpost_p.confl_ok hc_ne
      k2_pre_rec_incons_finish hRecIncons hE hfin hno_inc hpost_p.inv hmv_p hpost_p.sync
        (hpost_p.pres.lvl.trans hlvl3) hframe_p hc_lt hc_fals (kp_of_raw hm_p))
    (fun hc_ff =>
      hAfter tlim confl_p ks_p m_p hno_inc hkh_p hc_ff hframe_p
        (k2_solveLoopInv_of_lvl0 hpost_p.inv hpost_p.sync (hpost_p.pres.lvl.trans hlvl3) hframe_p)
        (kp_of_raw hm_p))

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
