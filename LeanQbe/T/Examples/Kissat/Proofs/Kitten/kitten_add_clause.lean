/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1FlipHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Analyze
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Proof of `kitten_add_clause` (`Proofs.Kitten.kitten_add_clause`)

Proves `kitten_add_clause_full_wp` (full `FullMem`-free contract covering `glue_used[33]` HWM
tracking, prefix preservation, `KittenLitsBounded`, and `sz ≥ 2` preservation) and derives
`kitten_add_clause_wp` against `Spec.Kitten.kittenAddClauseSpec` (`0` `Proof.*` imports,
`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC.Ext FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Pure `Nat`/`BitVec`, Separation & `FC.Head` Micro-Kit -/
private theorem ac_z64_eq (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    have hx : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]
private theorem ac_addr4 (b : BitVec 64) {x : BitVec 32} {i : Nat} (hi : x.toNat = i) :
    b + x.setWidth 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * i) := by
  subst hi; congr 1; rw [← ac_z64_eq]
  change BitVec.ofNat 64 x.toNat * 4#64 = BitVec.ofNat 64 (4 * x.toNat)
  rw [BitVec.ofNat_mul, BitVec.mul_comm]
private theorem ac_addr4_s (b : BitVec 64) {x : BitVec 32} {i : Nat}
    (hi : x.signExtend 64 = BitVec.ofNat 64 i) :
    b + x.signExtend 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * i) := by
  congr 1; rw [hi]; change BitVec.ofNat 64 i * 4#64 = BitVec.ofNat 64 (4 * i)
  rw [BitVec.ofNat_mul, BitVec.mul_comm]
private theorem ac_add1 {x : BitVec 32} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx hn)]
private theorem ac_shr1 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem ac_shl1 {x : BitVec 32} (hx : x.toNat < 32768) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hx (by decide)) (by decide))]
private theorem ac_shl1_or1 {x : BitVec 32} (hx : x.toNat < 32768) :
    ((x <<< 1#32) ||| 1#32).toNat = 2 * x.toNat + 1 := by
  have hsh : (x <<< (1 : Nat)).toNat = x.toNat <<< 1 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hx (by decide)) (by decide))]
  rw [BitVec.toNat_or, show (x <<< 1#32).toNat = (x <<< (1 : Nat)).toNat from rfl, hsh,
    show (1#32 : BitVec 32).toNat = 1 from rfl,
    ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2 ^ 1),
    Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
private theorem ac_sub_lt {i n : Nat} (hi : i < n) : n - (i + 1) < n - i :=
  Nat.sub_lt_sub_left hi (Nat.lt_succ_self _)
private theorem ac_lt_2mul_of_div2_lt {w n : Nat} (h : w / 2 < n) : w < 2 * n := by
  have h1 : 2 * (w / 2) + w % 2 < 2 * (w / 2) + 2 :=
    Nat.add_lt_add_left (Nat.mod_lt w (by decide : 0 < 2)) (2 * (w / 2))
  rw [Nat.div_add_mod] at h1
  have hle : 2 * (w / 2) + 2 ≤ 2 * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 h
  exact Nat.lt_of_lt_of_le h1 hle
private theorem ac_div2_lt_ne_2mul {l hw v : Nat} (hl : l / 2 < hw) (hv : hw ≤ v) :
    l ≠ 2 * v ∧ l ≠ 2 * v + 1 :=
  have h2 : l < 2 * v := ac_lt_2mul_of_div2_lt (Nat.lt_of_lt_of_le hl hv)
  ⟨Nat.ne_of_lt h2, Nat.ne_of_lt (Nat.lt_trans h2 (Nat.lt_succ_self _))⟩
private theorem ac_hdr_lt25 (ks : KittenState) {i : Nat} (hi : i < 25) :
    i < (kittenHdrWords ks).length :=
  Nat.lt_of_lt_of_le hi (by rw [kittenHdrWords, List.length_append]; exact Nat.le_add_right 25 _)
private theorem ac_hdr29_eq (ks : KittenState) (hlen : ks.hdrTail.length = 7) :
    (kittenHdrWords ks)[29]'(by rw [kittenHdrWords_length hlen]; decide) =
      ks.hdrTail[4]?.getD 0#32 := by
  have h4 : 4 < ks.hdrTail.length := by rw [hlen]; decide
  rw [List.getElem?_eq_getElem h4, Option.getD_some]; rfl
private theorem ac_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)
private theorem ac_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  ac_ld_l (sep_comm P Q ▸ h) hl
private theorem ac_ld_r4 {A B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m)
    (hl : ∀ {m1}, E m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  ac_ld_r h fun h => ac_ld_r h fun h => ac_ld_r h fun h => ac_ld_r h hl
private theorem ac_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let ⟨hok, hp'⟩ := hs hp
  ⟨storeOk_frame hm hok, sep_eq_subst hp' (storeMem_frame hm hok v)⟩
private theorem ac_st_r {P Q Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  let ⟨hok, h'⟩ := ac_st_l (sep_comm P Q ▸ h) hs; ⟨hok, sep_comm Q' P ▸ h'⟩
private theorem ac_st_r4 {A B C D E E' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m)
    (hs : ∀ {m1}, E m1 → storeOk m1 t a ∧ E' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ (B ⋆ (C ⋆ (D ⋆ E')))) (storeMem m t a v) :=
  ac_st_r h fun h => ac_st_r h fun h => ac_st_r h fun h => ac_st_r h hs
private theorem ac_st_arr {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    {i : Nat} {m : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ h); ⟨h1, sep_comm _ P ▸ h2⟩
private theorem ac_perm_in {A S G X R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ S ⋆ G ⋆ X ⋆ R) m) : (A ⋆ (G ⋆ (X ⋆ (S ⋆ R)))) m := by
  rw [sep_assoc (A ⋆ S ⋆ G) X R, sep_assoc (A ⋆ S) G (X ⋆ R), sep_assoc A S (G ⋆ (X ⋆ R)),
    sep_comm S (G ⋆ (X ⋆ R)), sep_assoc G (X ⋆ R) S, sep_assoc X R S, sep_comm R S] at h
  exact h
private theorem ac_perm_scr {A G X S R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (G ⋆ (X ⋆ (S ⋆ R)))) m) : (S ⋆ (A ⋆ (G ⋆ (X ⋆ R)))) m := by
  rw [sep_comm S R, ← sep_assoc X R S, sep_comm (X ⋆ R) S, ← sep_assoc G S (X ⋆ R), sep_comm G S,
    sep_assoc S G (X ⋆ R), ← sep_assoc A S (G ⋆ (X ⋆ R)), sep_comm A S,
    sep_assoc S A (G ⋆ (X ⋆ R))] at h
  exact h
private theorem ac_perm_k2 {T K A G X R : Mem 64 → Prop} {m : Mem 64}
    (h : ((T ⋆ K) ⋆ (A ⋆ (G ⋆ (X ⋆ R)))) m) : (K ⋆ (T ⋆ (A ⋆ (G ⋆ (X ⋆ R))))) m := by
  rw [sep_comm T K, sep_assoc K T _] at h; exact h
private theorem ac_perm_fin1 {K T A G X R : Mem 64 → Prop} {m : Mem 64}
    (h : (K ⋆ (T ⋆ (A ⋆ (G ⋆ (X ⋆ R))))) m) : ((T ⋆ K) ⋆ (A ⋆ (G ⋆ (X ⋆ R)))) m := by
  rw [← sep_assoc K T _, sep_comm K T] at h; exact h
private theorem ac_perm_fin2 {S A G X R : Mem 64 → Prop} {m : Mem 64}
    (h : (S ⋆ (A ⋆ (G ⋆ (X ⋆ R)))) m) : (A ⋆ S ⋆ G ⋆ X ⋆ R) m := by
  rw [← sep_assoc S A _, sep_comm S A, ← sep_assoc (A ⋆ S) G _, ← sep_assoc (A ⋆ S ⋆ G) X _] at h
  exact h
private theorem ac_perm_xs_in {K T A G X R : Mem 64 → Prop} {m : Mem 64}
    (h : (K ⋆ (T ⋆ (A ⋆ (G ⋆ (X ⋆ R))))) m) : (K ⋆ (X ⋆ (T ⋆ (A ⋆ (G ⋆ R))))) m := by
  rw [← sep_assoc G X R, sep_comm G X, sep_assoc X G R,
    ← sep_assoc A X (G ⋆ R), sep_comm A X, sep_assoc X A (G ⋆ R),
    ← sep_assoc T X (A ⋆ (G ⋆ R)), sep_comm T X, sep_assoc X T (A ⋆ (G ⋆ R))] at h
  exact h
private theorem ac_perm_xs_out {K T A G X R : Mem 64 → Prop} {m : Mem 64}
    (h : (K ⋆ (X ⋆ (T ⋆ (A ⋆ (G ⋆ R))))) m) : (K ⋆ (T ⋆ (A ⋆ (G ⋆ (X ⋆ R))))) m := by
  rw [← sep_assoc X T _, sep_comm X T, sep_assoc T X _,
    ← sep_assoc X A _, sep_comm X A, sep_assoc A X _,
    ← sep_assoc X G _, sep_comm X G, sep_assoc G X _] at h
  exact h
private theorem ac_perm_wrap_in {D A G S X R : Mem 64 → Prop} {m : Mem 64}
    (h : ((D ⋆ A) ⋆ G ⋆ S ⋆ X ⋆ R) m) : (A ⋆ S ⋆ G ⋆ X ⋆ (D ⋆ R)) m := by
  rw [sep_comm D A, sep_assoc A D G, sep_comm D G, ← sep_assoc A G D,
    sep_assoc (A ⋆ G) D S, sep_comm D S, ← sep_assoc (A ⋆ G) S D,
    sep_assoc (A ⋆ G ⋆ S) D X, sep_comm D X, ← sep_assoc (A ⋆ G ⋆ S) X D,
    sep_assoc (A ⋆ G ⋆ S ⋆ X) D R, sep_assoc A G S, sep_comm G S, ← sep_assoc A S G] at h
  exact h
private theorem ac_perm_wrap_out {D A G S X R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ S ⋆ G ⋆ X ⋆ (D ⋆ R)) m) : ((D ⋆ A) ⋆ G ⋆ S ⋆ X ⋆ R) m := by
  rw [← sep_assoc (A ⋆ S ⋆ G ⋆ X) D R, sep_assoc (A ⋆ S ⋆ G) X D, sep_comm X D,
    ← sep_assoc (A ⋆ S ⋆ G) D X, sep_assoc (A ⋆ S) G D, sep_comm G D, ← sep_assoc (A ⋆ S) D G,
    sep_assoc A S D, sep_comm S D, ← sep_assoc A D S, sep_comm A D,
    sep_assoc (D ⋆ A) S G, sep_comm S G, ← sep_assoc (D ⋆ A) G S] at h
  exact h
private def K2AddBox (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (Rfr : Mem 64 → Prop) (m : Mem 64) : Prop :=
  K2AnalyzeMem E kPtr ks Rfr m
private theorem ac_ld_hdr {E kPtr ks Rfr m} {i : Nat}
    (hi : i < (kittenHdrWords ks).length) (hm : K2AddBox E kPtr ks Rfr m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * i)) = some ((kittenHdrWords ks)[i]'hi) :=
  loadVal_array (by decide) hi hm
private theorem ac_st_hdr {E kPtr ks Rfr m} {i : Nat} (v : BitVec 32)
    (hi : i < (kittenHdrWords ks).length) (hm : K2AddBox E kPtr ks Rfr m)
    (ks' : KittenState) (h0 : (kittenHdrWords ks).set i v = kittenHdrWords ks')
    (h1 : K2AnalyzeMem E kPtr ks' Rfr =
      (array (t := i32) kPtr (kittenHdrWords ks') ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                          (kittenAnalyzeRest E kPtr ks ⋆ Rfr)))))))))))) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K2AddBox E kPtr ks' Rfr (storeMem m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  let ⟨hs1, hs2⟩ := store_array (t := i32) v (by decide) hi hm
  ⟨hs1, by change K2AnalyzeMem _ _ _ _ _; rw [h1, ← h0]; exact hs2⟩
private theorem ac_st_clOff {E kPtr ks Rfr m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.clOff.length) (hm : K2AddBox E kPtr ks Rfr m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClOff) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K2AddBox E kPtr { ks with clOff := ks.clOff.set i v } Rfr
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClOff) + BitVec.ofNat 64 (i32.bytes * i))
        v) :=
  ac_st_r4 hm fun h => ac_st_r h fun h => ac_st_r h fun h => ac_st_r h fun h =>
    store_array (t := i32) v (by decide) hi h
private theorem ac_st_clSz {E kPtr ks Rfr m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.clSz.length) (hm : K2AddBox E kPtr ks Rfr m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClSz) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K2AddBox E kPtr { ks with clSz := ks.clSz.set i v } Rfr
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClSz) + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  ac_st_r4 hm fun h => ac_st_r4 h fun h => store_array (t := i32) v (by decide) hi h
private theorem ac_st_arena {E kPtr ks Rfr m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.arena.length) (hm : K2AddBox E kPtr ks Rfr m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K2AddBox E kPtr { ks with arena := ks.arena.set i v } Rfr
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.ofNat 64 (i32.bytes * i))
        v) :=
  ac_st_r4 hm fun h => ac_st_r4 h fun h => ac_st_r h fun h =>
    store_array (t := i32) v (by decide) hi h
private theorem ac_st_units {E kPtr ks Rfr m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.units.length) (hm : K2AddBox E kPtr ks Rfr m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oUnits) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K2AddBox E kPtr { ks with units := ks.units.set i v } Rfr
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oUnits) + BitVec.ofNat 64 (i32.bytes * i))
        v) :=
  ac_st_r4 hm fun h => ac_st_r4 h fun h => ac_st_r h fun h => ac_st_r h fun h =>
    ac_st_l h fun h => ac_st_arr (t := i32) v (by decide) hi h
private theorem ac_ld_xs_box {E kPtr ks lits_ptr xs Rother m} {i : Nat}
    (hi : i < xs.length) (hm : K2AddBox E kPtr ks (array (t := i32) lits_ptr xs ⋆ Rother) m) :
    loadVal m i32 (lits_ptr + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  ac_ld_r4 hm fun h => ac_ld_r4 h fun h => ac_ld_r h fun h => ac_ld_r h fun h =>
    ac_ld_r h fun h => loadVal_array (by decide) hi h
private theorem ac_ld_hdr64 {hp : BitVec 64} {hdrTail : List (BitVec 64)} {Rest : Mem 64 → Prop}
    {m : Mem 64} {off : BitVec 64} {i : Nat}
    (hoff : hp + off = hp + 32#64 + BitVec.ofNat 64 (i64.bytes * i))
    (hi : i < hdrTail.length) (hm : (array (t := i64) (hp + 32#64) hdrTail ⋆ Rest) m) :
    loadVal m i64 (hp + off) = some (hdrTail[i]'hi) :=
  hoff ▸ loadVal_array (t := i64) (by decide) hi hm

section HeadComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
private theorem ac_wp_ptr32 {base : BitVec 64} {idx : Arg Val i32} {i : Nat}
    {k : K1 rs i64} (hi : idx.val.toNat = i)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (i32.bytes * i), ())) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ k) m :=
  head_wp_zext (va := idx.val) rfl (by decide) <|
    head_wp_mul (va := idx.val.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.val.setWidth 64 * 4#64) rfl rfl <| by
      rw [ac_addr4 base hi]; exact hk
private theorem ac_wp_ld32 {base : BitVec 64} {idx : Arg Val i32} {i : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hi : idx.val.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 => .load i32 (.var p3.1) k) m :=
  head_wp_zext (va := idx.val) rfl (by decide) <|
    head_wp_mul (va := idx.val.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.val.setWidth 64 * 4#64) rfl rfl <|
    head_wp_load (ac_addr4 base hi) hl hk
private theorem ac_wp_ld32_s {base : BitVec 64} {idx : BitVec 32} {i : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hi : idx.signExtend 64 = BitVec.ofNat 64 i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.sext 32 64, (.imm idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 => .load i32 (.var p3.1) k) m :=
  head_wp_sext (va := idx) rfl (by decide) <|
    head_wp_mul (va := idx.signExtend 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.signExtend 64 * 4#64) rfl rfl <|
    head_wp_load (ac_addr4_s base hi) hl hk
private theorem ac_wp_st32 {base : BitVec 64} {idx val : Arg Val i32} {i : Nat} {vv : BitVec 32}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) vv))
    (hi : idx.val.toNat = i) (hv : val.val = vv) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 =>
      .store (t := i32) val (.var p3.1) k) m :=
  head_wp_zext (va := idx.val) rfl (by decide) <|
    head_wp_mul (va := idx.val.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.val.setWidth 64 * 4#64) rfl rfl <|
    ⟨ac_addr4 base hi ▸ hs.1, hk _ (hv ▸ ac_addr4 base hi ▸ hs.2)⟩
private theorem ac_wp_st32_s {base : BitVec 64} {idx : BitVec 32} {val : Arg Val i32}
    {i : Nat} {vv : BitVec 32} {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) vv))
    (hi : idx.signExtend 64 = BitVec.ofNat 64 i) (hv : val.val = vv)
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.sext 32 64, (.imm idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 =>
      .store (t := i32) val (.var p3.1) k) m :=
  head_wp_sext (va := idx) rfl (by decide) <|
    head_wp_mul (va := idx.signExtend 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.signExtend 64 * 4#64) rfl rfl <|
    ⟨ac_addr4_s base hi ▸ hs.1, hk _ (hv ▸ ac_addr4_s base hi ▸ hs.2)⟩
private theorem ac_wp_st {addr : BitVec 64} {val : Arg Val i32} {vv : BitVec 32}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i32 addr ∧ P (storeMem m i32 addr vv))
    (hv : val.val = vv) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) val (.var addr) k) m :=
  ⟨hs.1, hk _ (hv ▸ hs.2)⟩
private theorem ac_wp_ld64_off {hp off v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hl : loadVal m i64 (hp + off) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm off, ())⟩ fun p => .load i64 (.var p.1) k) m :=
  head_wp_add (va := hp) (vb := off) rfl rfl <| head_wp_load rfl hl hk
private theorem ac_jnz_ult {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ac_jnz_ugt {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ac_jnz_ugt_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ac_jnz_uge {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem ac_jnz_eq_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem ac_jnz_ne_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))

end HeadComb

/-! ## 2. Pure HWM, `sz = 1`, & `sz ≥ 2` Postcondition Helpers -/

private theorem k2_hwm_clean_of_range {L : KittenLayout} {hw0 hw' : BitVec 32}
    {ks ks' : KittenState} (hhwm : KittenHwmClean L hw0 ks) (hmv_eq : ks'.max_v = ks.max_v)
    (hfin : hw0 = 0xFFFFFFFF#32 ∧ hw' = 0xFFFFFFFF#32 ∨
      (hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw'.toNat ∧ hw'.toNat ≤ ks.max_v.toNat ∧
        ∀ v, hw'.toNat ≤ v → v < ks.max_v.toNat →
          ks'.lvlArr[v]? = ks.lvlArr[v]? ∧ ks'.rsn[v]? = ks.rsn[v]? ∧
          ks'.flags[v]? = ks.flags[v]? ∧ ks'.vals[2 * v]? = ks.vals[2 * v]? ∧
          ks'.vals[2 * v + 1]? = ks.vals[2 * v + 1]? ∧
          ks'.whead[2 * v]? = ks.whead[2 * v]? ∧
          ks'.whead[2 * v + 1]? = ks.whead[2 * v + 1]? ∧
          ks'.wtail[2 * v]? = ks.wtail[2 * v]? ∧
          ks'.wtail[2 * v + 1]? = ks.wtail[2 * v + 1]?)) :
    KittenHwmClean L hw' ks' := by
  rcases hfin with ⟨rfl, rfl⟩ | ⟨hne, hle1, hle2, heq⟩
  · exact Or.inl rfl
  · rcases hhwm with rfl | ⟨h1, h2, h3, _, hcl⟩
    · exact absurd rfl hne
    · refine Or.inr ⟨hmv_eq ▸ h1, hmv_eq ▸ h2, hmv_eq ▸ h3, hmv_eq ▸ hle2, fun v hvw hvm => ?_⟩
      rw [hmv_eq] at hvm
      have ha := heq v hvw hvm; have hc := hcl v (Nat.le_trans hle1 hvw) hvm
      rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
        ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2]
      exact hc

private theorem k2_hwm_eq_of_ticks_watch {ks : KittenState} (tk cid l0 l1 : BitVec 32)
    {hw : Nat} (hl0 : l0.toNat / 2 < hw) (hl1 : l1.toNat / 2 < hw) :
    let st := kittenWatchStep { ks with ticks := tk } cid l0 l1
    ∀ v, hw ≤ v → v < ks.max_v.toNat →
      st.lvlArr[v]? = ks.lvlArr[v]? ∧ st.rsn[v]? = ks.rsn[v]? ∧
      st.flags[v]? = ks.flags[v]? ∧ st.vals[2 * v]? = ks.vals[2 * v]? ∧
      st.vals[2 * v + 1]? = ks.vals[2 * v + 1]? ∧ st.whead[2 * v]? = ks.whead[2 * v]? ∧
      st.whead[2 * v + 1]? = ks.whead[2 * v + 1]? ∧
      st.wtail[2 * v]? = ks.wtail[2 * v]? ∧ st.wtail[2 * v + 1]? = ks.wtail[2 * v + 1]? :=
  fun v hv _ => by
    have h0 := ac_div2_lt_ne_2mul hl0 hv
    have h1 := ac_div2_lt_ne_2mul hl1 hv
    dsimp only [kittenWatchStep, kittenWatchStep0]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_,
      by rw [List.getElem?_set_ne h1.1, List.getElem?_set_ne h0.1],
      by rw [List.getElem?_set_ne h1.2, List.getElem?_set_ne h0.2]⟩
    · by_cases ha : ks.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 <;>
      by_cases hb : (ks.wtail.set l0.toNat (cid <<< (1 : Nat)))[l1.toNat]?.getD 0xFFFFFFFF#32 =
        0xFFFFFFFF#32 <;>
      simp only [ha, hb, ↓reduceIte, List.getElem?_set_ne h1.1, List.getElem?_set_ne h0.1]
    · by_cases ha : ks.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 <;>
      by_cases hb : (ks.wtail.set l0.toNat (cid <<< (1 : Nat)))[l1.toNat]?.getD 0xFFFFFFFF#32 =
        0xFFFFFFFF#32 <;>
      simp only [ha, hb, ↓reduceIte, List.getElem?_set_ne h1.2, List.getElem?_set_ne h0.2]

private theorem k2_add_clause_hwm_id {L : KittenLayout} {ks : KittenState} {hw0 hw' : BitVec 32}
    {gu' : List (BitVec 32)} {sz : BitVec 32} {xs : List (BitVec 32)}
    (hgu'_33 : gu'[33]? = some hw') (hhwm0' : KittenHwmClean L hw0 ks)
    (hhwm_rel : hw0 = 0xFFFFFFFF#32 ∧ hw' = 0xFFFFFFFF#32 ∨
      hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw'.toNat ∧ hw'.toNat ≤ ks.max_v.toNat ∧
        ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw'.toNat) :
    KittenHwmClean L (gu'[33]?.getD 0#32) ks := by
  rw [hgu'_33, Option.getD_some]; refine k2_hwm_clean_of_range hhwm0' rfl ?_
  rcases hhwm_rel with ⟨h0, h1⟩ | ⟨h0, h1, h2, _⟩
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1, h2, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private noncomputable def k2Sz1St1 (ks : KittenState) (lit tk' : BitVec 32) : KittenState :=
  { ks with
    arena := ks.arena.set ks.alen.toNat lit
    alen := ks.alen + 1#32
    clOff := ks.clOff.set ks.nc.toNat ks.alen
    clSz := ks.clSz.set ks.nc.toNat 1#32
    nc := ks.nc + 1#32
    ticks := tk' }

private noncomputable def k2Sz1StF
    (E : KittenSub) (ks : KittenState) (lit tk' : BitVec 32) : KittenState :=
  let st1 := k2Sz1St1 ks lit tk'
  let nu := ks.hdrTail[4]?.getD 0#32
  if nu.toNat < E.effV then
    { st1 with units := st1.units.set nu.toNat ks.nc,
               hdrTail := st1.hdrTail.set 4 (nu + 1#32) }
  else st1

private noncomputable def k2Sz1StR
    (E : KittenSub) (ks : KittenState) (lit tk' : BitVec 32) : KittenState :=
  let nu := ks.hdrTail[4]?.getD 0#32
  { k2Sz1St1 ks lit tk' with
    units := if nu.toNat < E.effV then ks.units.set nu.toNat ks.nc else ks.units
    hdrTail := if nu.toNat < E.effV then ks.hdrTail.set 4 (nu + 1#32) else ks.hdrTail }

private theorem k2_sz1_stF_eq (E : KittenSub) (ks : KittenState) (lit tk' : BitVec 32) :
    k2Sz1StF E ks lit tk' = k2Sz1StR E ks lit tk' := by
  dsimp only [k2Sz1StF, k2Sz1StR, k2Sz1St1]
  by_cases h : (ks.hdrTail[4]?.getD 0#32).toNat < E.effV <;> simp only [h, ↓reduceIte]

private theorem k2_sz1_watches_assign_ok {E : KittenSub} (hE : E.Valid)
    {P : (Nat → Bool) → Prop} {ks : KittenState} {lit tk' : BitVec 32}
    (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32) (hsync : KittenTrailSynced ks)
    (hnc1 : (ks.nc + 1#32).toNat = ks.nc.toNat + 1)
    (hcl_old : ∀ c < ks.nc.toNat,
      kittenClauseOff (k2Sz1StR E ks lit tk') c = kittenClauseOff ks c ∧
      kittenClauseSize (k2Sz1StR E ks lit tk') c = kittenClauseSize ks c ∧
      kittenClauseLits (k2Sz1StR E ks lit tk') c = kittenClauseLits ks c ∧
      (k2Sz1StR E ks lit tk').clSz[c]? = ks.clSz[c]?) :
    KittenWatchesOk (k2Sz1StR E ks lit tk') ∧
      KittenBaseAssignOk P (k2Sz1StR E ks lit tk') ∧
      KittenTrailSynced (k2Sz1StR E ks lit tk') := by
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hwF : KittenWatchesOk (k2Sz1StR E ks lit tk') := by
    obtain ⟨chains, wslot, hlen, hnd, hws_sum, hwc, hbnd⟩ := hinv.watches
    refine ⟨chains, fun w => if w / 2 < ks.nc.toNat then wslot w else w % 2,
      hlen, hnd, ?_, hwc, fun l hl w hw => ?_⟩
    · intro cid _hcid
      have h20 : (2 * cid) / 2 = cid := Nat.mul_div_right cid (by decide : 0 < 2)
      have h21 : (2 * cid + 1) / 2 = cid := by rw [Nat.mul_add_div (by decide : 0 < 2)]; rfl
      dsimp only; rw [h20, h21]
      by_cases hc : cid < ks.nc.toNat
      · simp only [hc, ↓reduceIte]; exact hws_sum cid hc
      · simp only [hc, ↓reduceIte, Nat.mul_mod_right, Nat.mul_add_mod]
    · dsimp only [k2Sz1StR, k2Sz1St1] at hl
      obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ := hbnd l hl w hw
      have hcid : w / 2 < ks.nc.toNat := Nat.div_lt_of_lt_mul hw1
      have hws_eq : (if w / 2 < ks.nc.toNat then wslot w else w % 2) = wslot w :=
        ite_eq_left_of_eq_true _ _ (eq_true hcid)
      have hws_lt : wslot w < 2 := by
        have hs := hws_sum (w / 2) hcid
        rcases Nat.mod_two_eq_zero_or_one w with hm0 | hm1
        · have heq : 2 * (w / 2) = w := by
            have h := Nat.div_add_mod w 2; rwa [hm0, Nat.add_zero] at h
          rw [heq] at hs
          exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (by rw [hs]; decide)
        · have heq : 2 * (w / 2) + 1 = w := by have h := Nat.div_add_mod w 2; rwa [hm1] at h
          rw [heq] at hs
          exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (by rw [hs]; decide)
      have ho := hcl_old (w / 2) hcid; have hwf := hcl.cl_wf (w / 2) hcid
      have har_get : ∀ off < 2,
          (ks.arena.set ks.alen.toNat lit)[kittenClauseOff ks (w / 2) + off]? =
            ks.arena[kittenClauseOff ks (w / 2) + off]? := fun off hoff =>
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hoff hw2) _) hwf.1))
      dsimp only; rw [hws_eq]
      refine ⟨by dsimp only [k2Sz1StR, k2Sz1St1]; rw [hnc1]
                 exact Nat.lt_of_lt_of_le hw1 (Nat.mul_le_mul_left 2 (Nat.le_succ _)),
        by rw [ho.2.1]; exact hw2,
        by rw [ho.1]; dsimp only [k2Sz1StR, k2Sz1St1]; rw [har_get (wslot w) hws_lt]; exact hw3,
        hw4,
        by change _ ∈ kittenClauseLits (k2Sz1StR E ks lit tk') (w / 2); rw [ho.2.2.1]; exact hw5,
        by rw [ho.2.1]; exact hw6,
        fun h2 => by
          rw [ho.2.1] at h2
          change (ks.wblit[w]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat =
            ((k2Sz1StR E ks lit tk').arena[
              kittenClauseOff (k2Sz1StR E ks lit tk') (w / 2) + (wslot w ^^^ 1)]?.getD 0#32).toNat
          rw [ho.1]; dsimp only [k2Sz1StR, k2Sz1St1]
          rw [har_get (wslot w ^^^ 1) (by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hws_lt with h0 | h1
            · rw [Nat.lt_one_iff.mp h0]; decide
            · rw [h1]; decide)]
          exact hw7 h2⟩
  have h := hinv.assign
  exact ⟨hwF,
    ⟨h.trl_end_le, h.prop_le, h.unass_eq, h.vals_dom, h.vals_neg_iff, h.vals_nz_iff_trl,
      h.trl_nodup, h.trl_lt, h.trl_lvl_le, h.unass_lvl_zero, h.trl_lvl_mono, h.dec_earliest,
      h.lvl0_ok⟩,
    hsync⟩

public theorem kittenAddClause_sz1_preserves {E : KittenSub} (hE : E.Valid)
    {P : (Nat → Bool) → Prop} {ks : KittenState} {lit tk' : BitVec 32}
    (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32) (hsync : KittenTrailSynced ks)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hfit : ks.alen.toNat + 1 ≤ E.acap)
    (hlit_nv : lit.toNat < 2 * ks.nv.toNat) (hent : kittenSemEntails P [lit.toNat]) :
    let st1 : KittenState :=
      { ks with
        arena := ks.arena.set ks.alen.toNat lit
        alen := ks.alen + 1#32
        clOff := ks.clOff.set ks.nc.toNat ks.alen
        clSz := ks.clSz.set ks.nc.toNat 1#32
        nc := ks.nc + 1#32
        ticks := tk' }
    let nu := ks.hdrTail[4]?.getD 0#32
    let stF : KittenState :=
      if nu.toNat < E.effV then
        { st1 with units := st1.units.set nu.toNat ks.nc,
                   hdrTail := st1.hdrTail.set 4 (nu + 1#32) }
      else st1
    KittenInv E.cap P stF ∧ KittenTrailSynced stF ∧
      (∀ M, lit.toNat < 2 * M → KittenLitsBounded M ks → KittenLitsBounded M stF) := by
  change KittenInv E.cap P (k2Sz1StF E ks lit tk') ∧
    KittenTrailSynced (k2Sz1StF E ks lit tk') ∧
    (∀ M, lit.toNat < 2 * M → KittenLitsBounded M ks →
      KittenLitsBounded M (k2Sz1StF E ks lit tk'))
  rw [k2_sz1_stF_eq]
  have hm := kittenSub_effV_bounds hE; have hmc := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv; have hcl := kittenInv_clauses_at hE hinv hmv
  have hnc1 : (ks.nc + 1#32).toNat = ks.nc.toNat + 1 :=
    ac_add1 hnc_lt (Nat.lt_of_le_of_lt hmc.2 (by decide))
  have hal1 : (ks.alen + 1#32).toNat = ks.alen.toNat + 1 :=
    ac_add1 (Nat.lt_of_succ_le hfit) (Nat.lt_trans hac.2 (by decide))
  have hcl_old : ∀ c < ks.nc.toNat,
      kittenClauseOff (k2Sz1StR E ks lit tk') c = kittenClauseOff ks c ∧
      kittenClauseSize (k2Sz1StR E ks lit tk') c = kittenClauseSize ks c ∧
      kittenClauseLits (k2Sz1StR E ks lit tk') c = kittenClauseLits ks c ∧
      (k2Sz1StR E ks lit tk').clSz[c]? = ks.clSz[c]? := fun c hc => by
    have hwf := hcl.cl_wf c hc
    have hoff : kittenClauseOff (k2Sz1StR E ks lit tk') c = kittenClauseOff ks c := by
      unfold kittenClauseOff; dsimp only [k2Sz1StR, k2Sz1St1]
      rw [List.getElem?_set_ne (Nat.ne_of_gt hc)]
    have hcs : (k2Sz1StR E ks lit tk').clSz[c]? = ks.clSz[c]? := by
      dsimp only [k2Sz1StR, k2Sz1St1]; rw [List.getElem?_set_ne (Nat.ne_of_gt hc)]
    have hsz : kittenClauseSize (k2Sz1StR E ks lit tk') c = kittenClauseSize ks c := by
      unfold kittenClauseSize; rw [hcs]
    refine ⟨hoff, hsz, ?_, hcs⟩
    unfold kittenClauseLits; rw [hoff, hsz]; dsimp only [k2Sz1StR, k2Sz1St1]; congr 1
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_set]
    · intro k hk1 _
      have hk_lt : k < kittenClauseSize ks c := by
        simp only [List.length_take] at hk1; exact Nat.lt_of_lt_of_le hk1 (Nat.min_le_left _ _)
      have hne : ks.alen.toNat ≠ kittenClauseOff ks c + k :=
        Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hwf.1)
      simp only [List.getElem_take, List.getElem_drop]
      rw [List.getElem_set_ne hne]
  obtain ⟨hwF, hbaF, hsyncF⟩ := k2_sz1_watches_assign_ok hE hinv hmv hsync hnc1 hcl_old
  have hshR : (k2Sz1StR E ks lit tk').ShapesOk E :=
    { hsh with
      hdrTail_len := by
        dsimp only [k2Sz1StR]
        by_cases h : (ks.hdrTail[4]?.getD 0#32).toNat < E.effV <;>
          simp only [h, ↓reduceIte, List.length_set, hsh.hdrTail_len]
      clOff_len := List.length_set.trans hsh.clOff_len
      clSz_len := List.length_set.trans hsh.clSz_len
      units_len := by
        dsimp only [k2Sz1StR]
        by_cases h : (ks.hdrTail[4]?.getD 0#32).toNat < E.effV <;>
          simp only [h, ↓reduceIte, List.length_set, hsh.units_len]
      arena_len := List.length_set.trans hsh.arena_len }
  have hnew_off : kittenClauseOff (k2Sz1StR E ks lit tk') ks.nc.toNat = ks.alen.toNat := by
    unfold kittenClauseOff; dsimp only [k2Sz1StR, k2Sz1St1]
    rw [List.getElem?_set_self (hsh.clOff_len ▸ hnc_lt), Option.getD_some]
  have hnew_cs : (k2Sz1StR E ks lit tk').clSz[ks.nc.toNat]? = some 1#32 := by
    dsimp only [k2Sz1StR, k2Sz1St1]
    rw [List.getElem?_set_self (hsh.clSz_len ▸ hnc_lt)]
  have hnew_sz : kittenClauseSize (k2Sz1StR E ks lit tk') ks.nc.toNat = 1 := by
    unfold kittenClauseSize; rw [hnew_cs]; decide
  have hnew_lits : kittenClauseLits (k2Sz1StR E ks lit tk') ks.nc.toNat = [lit.toNat] := by
    unfold kittenClauseLits; rw [hnew_off, hnew_sz]; dsimp only [k2Sz1StR, k2Sz1St1]
    have har_lt : ks.alen.toNat < ks.arena.length := hsh.arena_len ▸ Nat.lt_of_succ_le hfit
    have hsub1 : 1 ≤ ks.arena.length - ks.alen.toNat :=
      Nat.le_sub_of_add_le' (hsh.arena_len ▸ hfit)
    have h1 : ((ks.arena.set ks.alen.toNat lit).drop ks.alen.toNat).take 1 = [lit] := by
      apply List.ext_getElem
        (by simp only [List.length_take, List.length_drop, List.length_set,
          List.length_cons, List.length_nil, Nat.min_eq_left hsub1])
      intro k hk1 _
      have hk0 : k = 0 := by
        simp only [List.length_take] at hk1
        exact Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hk1 (Nat.min_le_left _ _))
      subst hk0; rw [List.getElem_cons_zero]
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
      exact List.getElem_set_self (by rw [List.length_set]; exact har_lt)
    rw [h1]; rfl
  have hclR : KittenClausesOk E P (k2Sz1StR E ks lit tk') := by
    refine ⟨hcl.acap_eq, hcl.max_v_eq, hcl.max_orig_eq, hcl.max_cl_eq, hcl.nv_le,
      by dsimp only [k2Sz1StR, k2Sz1St1]; rw [hnc1]; exact hnc_lt,
      by dsimp only [k2Sz1StR, k2Sz1St1]; rw [hal1]; exact hfit,
      hcl.nassump_le, hcl.nkl_le, hcl.nana_le, ?_, ?_, ?_, ?_, ?_,
      hcl.incons_ok, hcl.assump_ok, hcl.flags_clean⟩
    · dsimp only [k2Sz1StR]
      by_cases hlt : (ks.hdrTail[4]?.getD 0#32).toNat < E.effV
      · simp only [hlt, ↓reduceIte]
        have hnu1 := ac_add1 hlt (Nat.lt_of_le_of_lt hm.2.1 (by decide))
        rw [List.getElem?_set_self (by rw [hsh.hdrTail_len]; decide), Option.getD_some, hnu1]
        exact hlt
      · simp only [hlt, ↓reduceIte]; exact hcl.nunits_le
    · intro c hc; have hc' : c < ks.nc.toNat + 1 := by
        dsimp only [k2Sz1StR, k2Sz1St1] at hc; rwa [hnc1] at hc
      by_cases hlt : c < ks.nc.toNat
      · have ho := hcl_old c hlt; have hw := hcl.cl_wf c hlt
        refine ⟨by change _ ≤ (ks.alen + 1#32).toNat; rw [ho.1, ho.2.1, hal1]
                   exact Nat.le_trans hw.1 (Nat.le_succ _),
          by rw [ho.2.2.1]; exact hw.2.1,
          by rw [ho.2.2.1]; exact hw.2.2.1,
          by rw [ho.2.2.2]; exact hw.2.2.2.1,
          fun hlrn => by
            rw [ho.2.2.2] at hlrn ⊢
            obtain ⟨hle, hmono_a, hant⟩ := hw.2.2.2.2 hlrn
            refine ⟨by rw [ho.1]; exact hle,
              fun c1 hc1 => by
                have hc1' := Nat.lt_trans hc1 hlt
                rw [(hcl_old c1 hc1').1, (hcl_old c1 hc1').2.1, ho.1]
                exact hmono_a c1 hc1,
              fun j hj => ?_⟩
            have hne_a : ks.alen.toNat ≠
                kittenClauseOff ks c - ((ks.clSz[c]?.getD 0#32) >>> 16).toNat + j :=
              Nat.ne_of_gt <| Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) <| by
                rw [Nat.sub_add_cancel hle]; exact Nat.le_trans (Nat.le_add_right _ _) hw.1
            rw [ho.1, show (k2Sz1StR E ks lit tk').arena = ks.arena.set ks.alen.toNat lit from rfl,
              List.getElem?_set_ne hne_a]
            exact hant j hj⟩
      · have hce : c = ks.nc.toNat :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp hc') (Nat.le_of_not_lt hlt)
        subst hce
        refine ⟨by
            change _ ≤ (ks.alen + 1#32).toNat; rw [hnew_off, hnew_sz, hal1]; exact Nat.le_refl _,
          fun l hl => by rw [hnew_lits, List.mem_singleton] at hl; subst hl; exact hlit_nv,
          by rw [hnew_lits]; exact hent,
          by rw [hnew_cs]; decide,
          fun hlrn => by rw [hnew_cs] at hlrn; exact absurd rfl hlrn⟩
    · intro c1 c2 h12 hc2
      have hc2' : c2 < ks.nc.toNat + 1 := by
        dsimp only [k2Sz1StR, k2Sz1St1] at hc2; rwa [hnc1] at hc2
      have hc1 : c1 < ks.nc.toNat := Nat.lt_of_lt_of_le h12 (Nat.lt_succ_iff.mp hc2')
      have ho1 := hcl_old c1 hc1; rw [ho1.1, ho1.2.1]
      by_cases h2e : c2 = ks.nc.toNat
      · subst h2e; rw [hnew_off]; exact (hcl.cl_wf c1 hc1).1
      · have hc2_lt : c2 < ks.nc.toNat := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc2') h2e
        rw [(hcl_old c2 hc2_lt).1]; exact hcl.cl_mono c1 c2 h12 hc2_lt
    · intro i hi
      by_cases hlt : (ks.hdrTail[4]?.getD 0#32).toNat < E.effV
      · have hi' : i < (ks.hdrTail[4]?.getD 0#32).toNat + 1 := by
          dsimp only [k2Sz1StR] at hi; simp only [hlt, ↓reduceIte] at hi
          have hnu1 := ac_add1 hlt (Nat.lt_of_le_of_lt hm.2.1 (by decide))
          rwa [List.getElem?_set_self (by rw [hsh.hdrTail_len]; decide), Option.getD_some,
            hnu1] at hi
        by_cases hie : i = (ks.hdrTail[4]?.getD 0#32).toNat
        · subst hie
          have hu_eq : (k2Sz1StR E ks lit tk').units[(ks.hdrTail[4]?.getD 0#32).toNat]?.getD 0#32 =
              ks.nc := by
            dsimp only [k2Sz1StR]; simp only [hlt, ↓reduceIte]
            rw [List.getElem?_set_self (hsh.units_len ▸ hlt), Option.getD_some]
          rw [hu_eq, hnew_sz]
          exact ⟨by dsimp only [k2Sz1StR, k2Sz1St1]; rw [hnc1]; exact Nat.lt_succ_self _, rfl⟩
        · obtain ⟨hu_nc, hu_sz⟩ := hcl.units_ok i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi') hie)
          have hu_eq : (k2Sz1StR E ks lit tk').units[i]? = ks.units[i]? := by
            dsimp only [k2Sz1StR]; simp only [hlt, ↓reduceIte]
            exact List.getElem?_set_ne (Ne.symm hie)
          rw [hu_eq, (hcl_old _ hu_nc).2.1]
          exact ⟨by dsimp only [k2Sz1StR, k2Sz1St1]; rw [hnc1]; exact Nat.lt_succ_of_lt hu_nc,
            hu_sz⟩
      · have hi' : i < (ks.hdrTail[4]?.getD 0#32).toNat := by
          dsimp only [k2Sz1StR] at hi; simp only [hlt, ↓reduceIte] at hi; exact hi
        obtain ⟨hu_nc, hu_sz⟩ := hcl.units_ok i hi'
        have hu_eq : (k2Sz1StR E ks lit tk').units[i]? = ks.units[i]? := by
          dsimp only [k2Sz1StR]; simp only [hlt, ↓reduceIte]
        rw [hu_eq, (hcl_old _ hu_nc).2.1]
        exact ⟨by dsimp only [k2Sz1StR, k2Sz1St1]; rw [hnc1]; exact Nat.lt_succ_of_lt hu_nc, hu_sz⟩
    · dsimp only [k2Sz1StR, k2Sz1St1]; rw [hnc1]
      have hf1 : (if (ks.hdrTail[4]?.getD 0#32).toNat < E.effV then
          ks.hdrTail.set 4 ((ks.hdrTail[4]?.getD 0#32) + 1#32) else ks.hdrTail)[1]? =
          ks.hdrTail[1]? := by
        by_cases h : (ks.hdrTail[4]?.getD 0#32).toNat < E.effV
        · simp only [h, ↓reduceIte]; exact List.getElem?_set_ne (by decide)
        · simp only [h, ↓reduceIte]
      rw [hf1]
      rcases hcl.fail_cid_ok with hf | hf
      · exact Or.inl hf
      · exact Or.inr (Nat.lt_succ_of_lt hf)
  refine ⟨kittenInv_of_sub hE hshR hclR hwF hbaF ?_, hsyncF, fun M hM hBM => ?_⟩
  · intro i hi
    rw [show (k2Sz1StR E ks lit tk').trl_end = ks.trl_end from rfl] at hi
    rw [show (k2Sz1StR E ks lit tk').rsn = ks.rsn from rfl,
      show (k2Sz1StR E ks lit tk').trl = ks.trl from rfl]
    rcases hinv.reasons i hi with hff | ⟨hr_lt, hmem, hall⟩
    · exact Or.inl hff
    · have ho := hcl_old _ hr_lt
      exact Or.inr ⟨by dsimp only [k2Sz1StR, k2Sz1St1]; rw [hnc1]; exact Nat.lt_succ_of_lt hr_lt,
        by rw [ho.2.2.1]; exact hmem, fun l hl hne => by rw [ho.2.2.1] at hl; exact hall l hl hne⟩
  · refine ⟨fun cid hcid l hl => ?_, fun w hw hsz => by
      have hw' : w < 2 * (ks.nc.toNat + 1) := by
        dsimp only [k2Sz1StR, k2Sz1St1] at hw; rwa [hnc1] at hw
      by_cases hlt : w / 2 < ks.nc.toNat
      · rw [(hcl_old (w / 2) hlt).2.1] at hsz
        exact hBM.2 w (ac_lt_2mul_of_div2_lt hlt) hsz
      · have hce : w / 2 = ks.nc.toNat :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hw')) (Nat.le_of_not_lt hlt)
        rw [hce, hnew_sz] at hsz; exact absurd hsz (by decide)⟩
    have hcid' : cid < ks.nc.toNat + 1 := by
      dsimp only [k2Sz1StR, k2Sz1St1] at hcid; rwa [hnc1] at hcid
    by_cases hlt : cid < ks.nc.toNat
    · rw [(hcl_old cid hlt).2.2.1] at hl; exact hBM.1 cid hlt l hl
    · have hce : cid = ks.nc.toNat :=
        Nat.le_antisymm (Nat.lt_succ_iff.mp hcid') (Nat.le_of_not_lt hlt)
      subst hce; rw [hnew_lits, List.mem_singleton] at hl; subst hl; exact hM

private noncomputable def k2AddStM
    (ks : KittenState) (ar : List (BitVec 32)) (sz : BitVec 32) : KittenState :=
  { ks with
    arena := ar, alen := ks.alen + sz,
    clOff := ks.clOff.set ks.nc.toNat ks.alen,
    clSz := ks.clSz.set ks.nc.toNat sz, nc := ks.nc + 1#32 }

public theorem kittenWatches_wtail_pre {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {l : BitVec 32} (hE : E.Valid) (hinv : KittenInv E.cap P ks)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hl : l.toNat < 2 * ks.nv.toNat) :
    (ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
        ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 ≠ ks.nc <<< 1)) ∧
    (ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
        ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 ≠ (ks.nc <<< 1 ||| 1#32))) := by
  have hmc := kittenSub_maxCl_bounds hE
  obtain ⟨chains, _, _, _, _, hwc, hbnd⟩ := hinv.watches
  have hwt := (hwc l.toNat hl).2
  cases hlast : (chains[l.toNat]?.getD []).getLast? with
  | none =>
    rw [hlast] at hwt; exact ⟨Or.inl hwt, Or.inl hwt⟩
  | some w =>
    rw [hlast] at hwt
    have hw_lt := (hbnd l.toNat hl w (List.mem_of_getLast? hlast)).1
    have hbw_eq : ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 w := hwt
    rw [hbw_eq]
    have hnc_32k : ks.nc.toNat < 32768 := Nat.lt_of_lt_of_le hnc_lt hmc.2
    have hw_2mc : w < 2 * E.maxCl :=
      Nat.lt_trans hw_lt (Nat.mul_lt_mul_of_pos_left hnc_lt (by decide))
    have hw_b : w < 2 ^ 32 :=
      Nat.lt_trans hw_2mc (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hmc.2) (by decide))
    have hlt2mc : (BitVec.ofNat 32 w).toNat < 2 * E.maxCl := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_b]; exact hw_2mc
    have hne0 : BitVec.ofNat 32 w ≠ ks.nc <<< 1 := fun heq => by
      have h2 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_b, ac_shl1 hnc_32k] at h2
      exact Nat.ne_of_lt hw_lt h2
    have hne1 : BitVec.ofNat 32 w ≠ (ks.nc <<< 1 ||| 1#32) := fun heq => by
      have h2 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_b,
        show (ks.nc <<< 1 ||| 1#32).toNat = ((ks.nc <<< 1#32) ||| 1#32).toNat from rfl,
        ac_shl1_or1 hnc_32k] at h2
      exact Nat.ne_of_lt (Nat.lt_trans hw_lt (Nat.lt_succ_self _)) h2
    exact ⟨Or.inr ⟨hlt2mc, hne0⟩, Or.inr ⟨hlt2mc, hne1⟩⟩

private theorem k2_add_clause_ge2_post {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {ar xs gu' : List (BitVec 32)} {sz tk' hw0 hw' : BitVec 32}
    (hlvl0 : ks.lvl = 0#32) (hsz2 : 2 ≤ sz.toNat) (hxs0 : 0 < xs.length) (hxs1 : 1 < xs.length)
    (hgu'_33 : gu'[33]? = some hw') (hhwm0' : KittenHwmClean L hw0 ks)
    (hhwm_rel : hw0 = 0xFFFFFFFF#32 ∧ hw' = 0xFFFFFFFF#32 ∨
      hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw'.toNat ∧ hw'.toNat ≤ ks.max_v.toNat ∧
        ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw'.toNat)
    (hpres2 : KittenInv L P (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]) ∧
      KittenTrailSynced (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]) ∧
      (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]).lvl = ks.lvl ∧
      (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]).nv = ks.nv ∧
      (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]).nassump = ks.nassump ∧
      (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]).assump = ks.assump ∧
      (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]).trl_end = ks.trl_end ∧
      (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]).unass = ks.unass ∧
      (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]).incons = ks.incons ∧
      (∀ M, (∀ j < sz.toNat, (xs[j]?.getD 0#32).toNat < 2 * M) →
        KittenLitsBounded M ks →
        KittenLitsBounded M (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]))) :
    let ksF := kittenWatchStep { k2AddStM ks ar sz with ticks := tk' } ks.nc xs[0] xs[1]
    KittenHwmClean L (gu'[33]?.getD 0#32) ksF ∧ KittenInv L P ksF ∧ KittenTrailSynced ksF ∧
      ksF.lvl = 0#32 ∧ ksF.nv = ks.nv ∧ ksF.nassump = ks.nassump ∧ ksF.assump = ks.assump ∧
      (2 ≤ sz.toNat → ksF.trl_end = ks.trl_end ∧ ksF.prop = ks.prop ∧
        ksF.unass = ks.unass ∧ ksF.incons = ks.incons) ∧
      (∀ M, (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * M) →
        KittenLitsBounded M ks → (∀ l ∈ kittenTrailLits ks, l < 2 * M) →
        KittenLitsBounded M ksF ∧ (∀ l ∈ kittenTrailLits ksF, l < 2 * M)) := by
  let ksW := kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]
  let ksF := kittenWatchStep { k2AddStM ks ar sz with ticks := tk' } ks.nc xs[0] xs[1]
  have hksF_eq : ksF = { ksW with ticks := tk' } := by
    dsimp only [ksF, ksW, k2AddStM, kittenWatchStep, kittenWatchStep0]; rfl
  have hhwmF : KittenHwmClean L (gu'[33]?.getD 0#32) ksF := by
    rw [hgu'_33, Option.getD_some]; refine k2_hwm_clean_of_range hhwm0' rfl ?_
    rcases hhwm_rel with ⟨h0, h1⟩ | ⟨h0, h1, h2, hlt⟩
    · exact Or.inl ⟨h0, h1⟩
    · have hx0 := hlt 0 (Nat.lt_of_lt_of_le (by decide : 0 < 2) hsz2)
      have hx1 := hlt 1 hsz2
      rw [List.getElem?_eq_getElem hxs0, Option.getD_some] at hx0
      rw [List.getElem?_eq_getElem hxs1, Option.getD_some] at hx1
      refine Or.inr ⟨h0, h1, h2, fun v hvw hvm => ?_⟩
      exact k2_hwm_eq_of_ticks_watch (ks := ks) tk' ks.nc xs[0] xs[1]
        (Nat.lt_of_succ_le hx0) (Nat.lt_of_succ_le hx1) v hvw hvm
  refine ⟨hhwmF,
    by change KittenInv L P ksF; rw [hksF_eq]; exact kittenAddTicks_preserves_inv hpres2.1 tk',
    by change KittenTrailSynced ksF; rw [hksF_eq]; exact hpres2.2.1,
    by change ksF.lvl = 0#32; rw [hksF_eq]; exact hpres2.2.2.1.trans hlvl0,
    by change ksF.nv = ks.nv; rw [hksF_eq]; exact hpres2.2.2.2.1,
    by change ksF.nassump = ks.nassump; rw [hksF_eq]; exact hpres2.2.2.2.2.1,
    by change ksF.assump = ks.assump; rw [hksF_eq]; exact hpres2.2.2.2.2.2.1,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun M hM hBM hTM =>
      ⟨by change KittenLitsBounded M ksF; rw [hksF_eq]
          exact hpres2.2.2.2.2.2.2.2.2.2 M hM hBM,
       by dsimp only [ksF, k2AddStM, kittenTrailLits, kittenWatchStep, kittenWatchStep0]
          exact hTM⟩⟩

private theorem k2_add_finish {P : (Nat → Bool) → Prop} {hp cap pScr pGu lits_ptr : BitVec 64}
    {hdrTail : List (BitVec 64)} {gu scr xs gu' : List (BitVec 32)} {sz hw0 hw' : BitVec 32}
    {R : Mem 64 → Prop} {Q : Post [.bool]}
    (hpre : KittenAddClauseFullPre P cap pScr pGu hdrTail gu scr xs sz)
    (hgu'_len : gu'.length = 64)
    (hgu_other : ∀ i < 64, i ≠ 5 → i ≠ 33 → gu'[i]? = gu[i]?)
    (hgu'_33 : gu'[33]? = some hw')
    (hhw0 : hw0 = gu[33]'(by rw [hpre.gu_len]; decide))
    (hhwm_rel : hw0 = 0xFFFFFFFF#32 ∧ hw' = 0xFFFFFFFF#32 ∨
      hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw'.toNat ∧
        hw'.toNat ≤ (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).max_v.toNat ∧
        ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw'.toNat)
    (hQ : ∀ (ok : Bool) (gu' scr' : List (BitVec 32)) (m' : Mem 64),
      KittenAddClauseFullPost P cap gu scr xs gu' scr' sz ok →
      (array (t := i64) (hp + 32#64) hdrTail ⋆ array (t := i32) pScr scr' ⋆
        array (t := i32) pGu gu' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' →
      Q (ok, ()) m') :
    let L := kittenLayoutOfCap cap.toNat
    let ks := kittenStateOfScratch L scr
    let E := kittenSubOf L ks.max_v.toNat
    let Rfr := array (t := i32) pScr (scr.take L.k6Base) ⋆
      (array (t := i64) (hp + 32#64) hdrTail ⋆
        (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆ R)))
    ∀ (ok : Bool) (ks' : KittenState) {m' : Mem 64},
      (kittenMem E (L.kPtr pScr) ks' ⋆ Rfr) m' →
      KittenInv L P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      ks'.lvl = 0#32 → ks'.nv = ks.nv → ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      (ok = false → ks' = ks) →
      (2 ≤ sz.toNat → ks'.trl_end = ks.trl_end ∧ ks'.prop = ks.prop ∧
        ks'.unass = ks.unass ∧ ks'.incons = ks.incons) →
      KittenHwmClean L (gu'[33]?.getD 0#32) ks' →
      (∀ M, (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * M) →
        KittenLitsBounded M ks → (∀ l ∈ kittenTrailLits ks, l < 2 * M) →
        KittenLitsBounded M ks' ∧ (∀ l ∈ kittenTrailLits ks', l < 2 * M)) →
      Q (ok, ()) m' := by
  intro L ks E Rfr ok ks' m' hm' hinv' hmv' hsync' hlvl' hnv' hna' hass' hne' hge2' hhwm_st hbnd
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scr_lt
  have hE : E.Valid := kittenSubOf_valid hL ks.max_v.toNat
  have hEcap : E.cap = L := kittenSubOf_cap L ks.max_v.toNat
  have hsh' : ks'.ShapesOk E := kittenInv_shapes_at hE (hEcap ▸ hinv') hmv'
  have hL_scr : L.scrLen = cap.toNat := kittenLayoutOfCap_scrLen hpre.scr_ge
  have hkb_le : L.k6Base ≤ scr.length :=
    hpre.scr_len ▸ hL_scr ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have htk_len : (scr.take L.k6Base).length = L.k6Base := List.length_take_of_le hkb_le
  let scr' := scr.take L.k6Base ++ kittenToSlab ks'
  have hscr'_len : scr'.length = cap.toNat := by
    dsimp only [scr']
    rw [List.length_append, htk_len, kittenToSlab_length hE hsh', hEcap]
    exact (Nat.add_assoc L.k6Base L.k6Fixed L.acap).symm.trans hL_scr
  have hpref : ∀ i < L.k6Base, scr'[i]? = scr[i]? := fun i hi => by
    rw [List.getElem?_append_left (by rw [htk_len]; exact hi), List.getElem?_take_of_lt hi]
  have hof : kittenStateOfScratch L scr' = ks' := by
    unfold kittenStateOfScratch scr'
    rw [List.drop_left' htk_len, ← hEcap]; exact kittenOfSlab_toSlab hE hsh' hmv'
  have hm_arr : (array (t := i64) (hp + 32#64) hdrTail ⋆ array (t := i32) pScr scr' ⋆
      array (t := i32) pGu gu' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' := by
    have hm1 : ((array (t := i32) pScr (scr.take L.k6Base) ⋆ kittenMem E (E.cap.kPtr pScr) ks') ⋆
        (array (t := i64) (hp + 32#64) hdrTail ⋆
          (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆ R)))) m' := by
      rw [hEcap]; exact ac_perm_fin1 hm'
    rw [kitten_append_eq_array_scratch hE (hEcap ▸ htk_len) hsh'] at hm1
    exact ac_perm_fin2 hm1
  have hgu_len33 : 33 < gu.length := by rw [hpre.gu_len]; decide
  have hhwm_post :
      (gu[33]? = some 0xFFFFFFFF#32 ∧ gu'[33]? = some 0xFFFFFFFF#32) ∨
      (gu[33]? ≠ some 0xFFFFFFFF#32 ∧ gu'[33]? ≠ some 0xFFFFFFFF#32 ∧
        (gu[33]?.getD 0#32).toNat ≤ (gu'[33]?.getD 0#32).toNat ∧
        (gu'[33]?.getD 0#32).toNat ≤ ks.max_v.toNat ∧
        ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ (gu'[33]?.getD 0#32).toNat) := by
    have hgu33 : gu[33]? = some hw0 := by rw [hhw0, List.getElem?_eq_getElem hgu_len33]
    rcases hhwm_rel with ⟨h0, h1⟩ | ⟨h0, h1, h2, h3⟩
    · exact Or.inl ⟨by rw [hgu33, h0], by rw [hgu'_33, h1]⟩
    · have hne_g : gu[33]? ≠ some 0xFFFFFFFF#32 := fun h => by
        rw [hgu33] at h; exact h0 (Option.some.inj h)
      have hne_g' : gu'[33]? ≠ some 0xFFFFFFFF#32 := fun h => by
        rw [hgu'_33] at h
        have he : hw' = 0xFFFFFFFF#32 := Option.some.inj h
        have hlt : hw'.toNat ≤ 8192 := Nat.le_trans h2 (Nat.le_trans hpre.inv.heff.2.1 hL.2.1)
        rw [he] at hlt; exact absurd hlt (by decide)
      refine Or.inr ⟨hne_g, hne_g', ?_, ?_, fun i hi => ?_⟩
      · rw [hgu33, hgu'_33, Option.getD_some, Option.getD_some]; exact h1
      · rw [hgu'_33, Option.getD_some]; exact h2
      · rw [hgu'_33, Option.getD_some]; exact h3 i hi
  exact hQ ok gu' scr' m'
    ⟨hgu'_len, hscr'_len, hpref, hgu_other, by rw [hof]; exact hhwm_st,
      by rw [hof]; exact hinv', by rw [hof]; exact hsync', by rw [hof]; exact hlvl',
      by rw [hof]; exact hnv', by rw [hof]; exact hna',
      by unfold kittenAssumpLits; rw [hof, hna', hass'],
      fun hok => by rw [hof, hne' hok], fun h2 => by rw [hof]; exact hge2' h2,
      fun M h1 h2 h3 => by rw [hof]; exact hbnd M h1 h2 h3, hhwm_post⟩ hm_arr

/-! ## 3. Subexpression Slices & HWM / Dispatch / Insertion Helpers -/

private c0_subexpr_slice! k2AddGuScanSub from kitten_add_clause_body at []
  cut [cont at [to_group, body 0, to_jnz, jnzF, to_group, body 0]]
private c0_subexpr! k2AddPostGuSub from kitten_add_clause_body at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0]
private c0_subexpr_slice! k2AddDispatchSub from k2AddPostGuSub at []
  cut [cont1 at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF],
       cont2 at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
                 to_jnz, jnzF]]
private c0_subexpr_slice! k2AddSz1StoreSub from k2AddPostGuSub at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF]
  cut [cont at [to_call]]
private c0_subexpr! k2AddSz1TailSub from k2AddPostGuSub at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_call, callSkip]
private c0_subexpr! k2AddGe2Sub from k2AddPostGuSub at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]

private theorem k2_add_clause_ge2 {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr lits_ptr : BitVec 64}
    {ks : KittenState} {xs gu' : List (BitVec 32)} {sz hw0 hw' : BitVec 32}
    {Rother : Mem 64 → Prop} {m : Mem 64}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hmc : ks.max_cl = E.mc32) (hsync : KittenTrailSynced ks) (hlvl0 : ks.lvl = 0#32)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hsz2 : 2 ≤ sz.toNat) (hsz_max : sz.toNat ≤ 16383)
    (hsz_le : sz.toNat ≤ xs.length) (hfit : ks.alen.toNat + sz.toNat ≤ E.acap)
    (hxlits : ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * ks.nv.toNat)
    (hent : kittenSemEntails P ((xs.take sz.toNat).map BitVec.toNat))
    (hgu'_33 : gu'[33]? = some hw') (hhwm0' : KittenHwmClean E.cap hw0 ks)
    (hhwm_rel : hw0 = 0xFFFFFFFF#32 ∧ hw' = 0xFFFFFFFF#32 ∨
      hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw'.toNat ∧ hw'.toNat ≤ ks.max_v.toNat ∧
        ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw'.toNat)
    (hm : (kittenMem E kPtr ks ⋆ (array (t := i32) lits_ptr xs ⋆ Rother)) m)
    (hfinish : ∀ (ok : Bool) (ks' : KittenState) {m' : Mem 64},
      (kittenMem E kPtr ks' ⋆ (array (t := i32) lits_ptr xs ⋆ Rother)) m' →
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      ks'.lvl = 0#32 → ks'.nv = ks.nv → ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      (ok = false → ks' = ks) →
      (2 ≤ sz.toNat → ks'.trl_end = ks.trl_end ∧ ks'.prop = ks.prop ∧
        ks'.unass = ks.unass ∧ ks'.incons = ks.incons) →
      KittenHwmClean E.cap (gu'[33]?.getD 0#32) ks' →
      (∀ M, (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * M) →
        KittenLitsBounded M ks → (∀ l ∈ kittenTrailLits ks, l < 2 * M) →
        KittenLitsBounded M ks' ∧ (∀ l ∈ kittenTrailLits ks', l < 2 * M)) →
      Q (ok, ()) m') :
    wp Γ Q X (k2AddGe2Sub lits_ptr sz kPtr ks.nc ks.alen
      (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
      (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
      (kPtr + BitVec.ofNat 64 (4 * E.oArena))) m := by
  have hacE := kittenSub_acap_bounds hE; have hnv_le := (kittenInv_clauses_at hE hinv hmv).nv_le
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hxs0 : 0 < xs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : 0 < 2) hsz2) hsz_le
  have hxs1 : 1 < xs.length := Nat.lt_of_lt_of_le hsz2 hsz_le
  let Rfr := array (t := i32) lits_ptr xs ⋆ Rother
  dsimp only [k2AddGe2Sub]
  refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 32))
    (fun p => (BitVec.ofNat 32 p.1, ())) (fun p => sz.toNat - p.1)
    (fun p m'' => p.1 ≤ sz.toNat ∧ p.2.length = E.acap ∧
      (∀ j < ks.alen.toNat, p.2[j]? = ks.arena[j]?) ∧
      (∀ j < p.1, p.2[ks.alen.toNat + j]? = xs[j]?) ∧
      K2AddBox E kPtr { ks with arena := p.2 } Rfr m'') ?_ ?_
  · intro _Ji hJi
    exact head_wp_jump rfl rfl (hJi (0, ks.arena) m
      ⟨Nat.zero_le _, hsh.arena_len, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _),
       kittenMem_to_k2Analyze hm⟩)
  · rintro _Ji ⟨i, ar⟩ m2 ⟨hi_le, har_len, hold, hnew, hm2⟩ ih
    rw [Blocks.get_here]; dsimp only
    have hi_b : i < 2 ^ 32 := Nat.lt_of_le_of_lt hi_le (Nat.lt_of_le_of_lt hsz_max (by decide))
    have hof_i : (BitVec.ofNat 32 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi_b]
    refine ac_jnz_ult (fun hi_lt0 => ?_) (fun hi_ge0 => ?_)
    · have hi_lt : i < sz.toNat := hof_i ▸ hi_lt0
      have hi_xs : i < xs.length := Nat.lt_of_lt_of_le hi_lt hsz_le
      have hal_i_lt : ks.alen.toNat + i < E.acap :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hfit
      have hidx : (ks.alen + BitVec.ofNat 32 i).toNat = ks.alen.toNat + i := by
        rw [BitVec.toNat_add, hof_i,
          Nat.mod_eq_of_lt (Nat.lt_trans hal_i_lt (Nat.lt_trans hacE.2 (by decide)))]
      have hi_ar : ks.alen.toNat + i < ar.length := har_len ▸ hal_i_lt
      have hi1_b : i + 1 < 2 ^ 32 :=
        Nat.lt_of_le_of_lt hi_lt (Nat.lt_of_le_of_lt hsz_max (by decide))
      have hadd_bv : BitVec.ofNat 32 i + (1 : BitVec 32) = BitVec.ofNat 32 (i + 1) :=
        BitVec.eq_of_toNat_eq <| by
          rw [BitVec.toNat_add, hof_i, show (1 : BitVec 32).toNat = 1 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi1_b]
      let ar' := ar.set (ks.alen.toNat + i) (xs[i]'hi_xs)
      refine head_wp_add rfl rfl <|
        ac_wp_ptr32 hidx <|
        ac_wp_ld32 (ac_ld_xs_box (ks := { ks with arena := ar }) hi_xs hm2) hof_i <|
        ac_wp_st (ac_st_arena (ks := { ks with arena := ar }) (xs[i]'hi_xs) hi_ar hm2) rfl
          fun mAr hmAr =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ?_
      dsimp only [LeanQbe.T.vals, Arg.val, Prod.fst]
      rw [hadd_bv]
      exact ih (i + 1, ar') mAr (ac_sub_lt hi_lt)
        ⟨hi_lt, List.length_set.trans har_len,
         fun j hj => by
           rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)))]
           exact hold j hj,
         fun j hj => by
           by_cases hji : j = i
           · subst hji; rw [List.getElem?_set_self hi_ar, List.getElem?_eq_getElem hi_xs]
           · rw [List.getElem?_set_ne (fun heq => hji (Nat.add_left_cancel heq).symm)]
             exact hnew j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hji),
         hmAr⟩
    · have hi_eq : i = sz.toNat := Nat.le_antisymm hi_le (hof_i ▸ hi_ge0)
      subst hi_eq
      let st0 : KittenState := { ks with arena := ar }
      let st1 : KittenState := { st0 with alen := ks.alen + sz }
      let st2 : KittenState := { st1 with clOff := ks.clOff.set ks.nc.toNat ks.alen }
      let st3 : KittenState := { st2 with clSz := ks.clSz.set ks.nc.toNat sz }
      let stM : KittenState := k2AddStM ks ar sz
      have hstM_sh : stM.ShapesOk E :=
        { hsh with
          clOff_len := List.length_set.trans hsh.clOff_len
          clSz_len := List.length_set.trans hsh.clSz_len
          arena_len := har_len }
      have hpres2 := kittenAddClause_ge2_preserves hE hinv hmv hsync hnc_lt hsz2 hsz_max
        hsz_le hfit har_len hold hnew hxlits hent
      have hco_len : ks.nc.toNat < st1.clOff.length := hsh.clOff_len ▸ hnc_lt
      have hcs_len : ks.nc.toNat < st2.clSz.length := hsh.clSz_len ▸ hnc_lt
      refine ac_wp_ptr32 (i := 13) rfl <| head_wp_add rfl rfl <|
        ac_wp_st (ac_st_hdr (i := 13) (ks.alen + sz) (ac_hdr_lt25 st0 (by decide)) hm2 st1 rfl rfl)
          rfl fun mA hmA =>
        ac_wp_st32 (ac_st_clOff (ks := st1) ks.alen hco_len hmA) rfl rfl fun mB hmB =>
        ac_wp_st32 (ac_st_clSz (ks := st2) sz hcs_len hmB) rfl rfl fun mC hmC =>
        ac_wp_ptr32 (i := 1) rfl <| head_wp_add rfl rfl <|
        ac_wp_st (ac_st_hdr (i := 1) (ks.nc + 1#32) (ac_hdr_lt25 st3 (by decide)) hmC stM rfl rfl)
          rfl fun mD hmD => ?_
      apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hAddTicks
      refine ⟨E, stM, Rfr, hE, hstM_sh, k2Analyze_to_kittenMem hmD, fun tk' m3 hm3 => ?_⟩
      dsimp only
      have hm3B : K2AddBox E kPtr { stM with ticks := tk' } Rfr m3 := kittenMem_to_k2Analyze hm3
      have hxl0_nv : xs[0].toNat < 2 * ks.nv.toNat := by
        have h0 := hxlits 0 (Nat.lt_of_lt_of_le (by decide : 0 < 2) hsz2)
        rwa [List.getElem?_eq_getElem hxs0, Option.getD_some] at h0
      have hxl1_nv : xs[1].toNat < 2 * ks.nv.toNat := by
        have h1 := hxlits 1 hsz2
        rwa [List.getElem?_eq_getElem hxs1, Option.getD_some] at h1
      have hxl0 : xs[0].toNat < 2 * E.effV :=
        Nat.lt_of_lt_of_le hxl0_nv (Nat.mul_le_mul_left 2 hnv_le)
      have hxl1 : xs[1].toNat < 2 * E.effV :=
        Nat.lt_of_lt_of_le hxl1_nv (Nat.mul_le_mul_left 2 hnv_le)
      have hwt0 := (kittenWatches_wtail_pre hE hinv hnc_lt hxl0_nv).1
      have hwt1 := (kittenWatches_wtail_pre hE hinv hnc_lt hxl1_nv).2
      refine ac_wp_ld32_s (ac_ld_xs_box hxs0 hm3B) (by decide) <|
        ac_wp_ld32_s (ac_ld_xs_box hxs1 hm3B) (by decide) ?_
      apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hWatch
      refine ⟨E, { stM with ticks := tk' }, Rfr, hE, { hstM_sh with }, hmv, hmc,
        hnc_lt, hxl0, hxl1, hwt0, hwt1, hm3, fun m4 hm4 => ?_⟩
      dsimp only
      have hpost := k2_add_clause_ge2_post (L := E.cap) (P := P) (tk' := tk')
        hlvl0 hsz2 hxs0 hxs1 hgu'_33 hhwm0' hhwm_rel hpres2
      exact head_wp_ret rfl <| hfinish true _ hm4 hpost.2.1 hmv hpost.2.2.1 hpost.2.2.2.1
        hpost.2.2.2.2.1 hpost.2.2.2.2.2.1 hpost.2.2.2.2.2.2.1
        (fun h => absurd h (by decide)) hpost.2.2.2.2.2.2.2.1 hpost.1 hpost.2.2.2.2.2.2.2.2

private theorem k2_add_clause_sz1_tail {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {L : KittenLayout} {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks st1t : KittenState} {xs gu' : List (BitVec 32)} {sz hw0 hw : BitVec 32}
    {Rfr : Mem 64 → Prop} {m2 : Mem 64}
    (hE : E.Valid) (hEcap : E.cap = L) (hmv_ks : ks.max_v = E.mv32)
    (hsh1t : st1t.ShapesOk E) (hnu_same : st1t.hdrTail[4]? = ks.hdrTail[4]?)
    (hst1t_eq : st1t.max_v = ks.max_v ∧ st1t.nv = ks.nv ∧ st1t.lvl = 0#32 ∧
      st1t.nassump = ks.nassump ∧ st1t.assump = ks.assump ∧ st1t.lvlArr = ks.lvlArr ∧
      st1t.rsn = ks.rsn ∧ st1t.flags = ks.flags ∧ st1t.vals = ks.vals ∧
      st1t.whead = ks.whead ∧ st1t.wtail = ks.wtail ∧
      st1t.trl = ks.trl ∧ st1t.trl_end = ks.trl_end)
    (hsz1 : sz.toNat = 1) (h0_xs : 0 < xs.length) (hgu'_33 : gu'[33]? = some hw)
    (hhwm0' : KittenHwmClean L hw0 ks)
    (hhwm_rel' : hw0 = 0xFFFFFFFF#32 ∧ hw = 0xFFFFFFFF#32 ∨
      hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw.toNat ∧ hw.toNat ≤ ks.max_v.toNat ∧
        ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw.toNat)
    (hinvF : KittenInv E.cap P
      (if (ks.hdrTail[4]?.getD 0#32).toNat < E.effV then
        { st1t with units := st1t.units.set (ks.hdrTail[4]?.getD 0#32).toNat ks.nc,
                    hdrTail := st1t.hdrTail.set 4 ((ks.hdrTail[4]?.getD 0#32) + 1#32) }
      else st1t))
    (hsyncF : KittenTrailSynced
      (if (ks.hdrTail[4]?.getD 0#32).toNat < E.effV then
        { st1t with units := st1t.units.set (ks.hdrTail[4]?.getD 0#32).toNat ks.nc,
                    hdrTail := st1t.hdrTail.set 4 ((ks.hdrTail[4]?.getD 0#32) + 1#32) }
      else st1t))
    (hbndF : ∀ M, xs[0].toNat < 2 * M → KittenLitsBounded M ks → KittenLitsBounded M
      (if (ks.hdrTail[4]?.getD 0#32).toNat < E.effV then
        { st1t with units := st1t.units.set (ks.hdrTail[4]?.getD 0#32).toNat ks.nc,
                    hdrTail := st1t.hdrTail.set 4 ((ks.hdrTail[4]?.getD 0#32) + 1#32) }
      else st1t))
    (hm2 : (kittenMem E kPtr st1t ⋆ Rfr) m2)
    (hfinish : ∀ (ok : Bool) (ks' : KittenState) {m' : Mem 64},
      (kittenMem E kPtr ks' ⋆ Rfr) m' →
      KittenInv L P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      ks'.lvl = 0#32 → ks'.nv = ks.nv → ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      (ok = false → ks' = ks) →
      (2 ≤ sz.toNat → ks'.trl_end = ks.trl_end ∧ ks'.prop = ks.prop ∧
        ks'.unass = ks.unass ∧ ks'.incons = ks.incons) →
      KittenHwmClean L (gu'[33]?.getD 0#32) ks' →
      (∀ M, (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * M) →
        KittenLitsBounded M ks → (∀ l ∈ kittenTrailLits ks, l < 2 * M) →
        KittenLitsBounded M ks' ∧ (∀ l ∈ kittenTrailLits ks', l < 2 * M)) →
      Q (ok, ()) m') :
    wp Γ Q X (k2AddSz1TailSub kPtr E.mv32 ks.nc
      (kPtr + BitVec.ofNat 64 (4 * E.oUnits))) m2 := by
  let nu := ks.hdrTail[4]?.getD 0#32
  let stF : KittenState :=
    if nu.toNat < E.effV then
      { st1t with
        units := st1t.units.set nu.toNat ks.nc
        hdrTail := st1t.hdrTail.set 4 (nu + 1#32) }
    else st1t
  have hmv_nat : E.mv32.toNat = E.effV := kittenSub_mv32_toNat hE
  have hhwm1 : KittenHwmClean L (gu'[33]?.getD 0#32) stF := by
    have hstF_eq : stF.max_v = ks.max_v ∧ stF.lvlArr = ks.lvlArr ∧ stF.rsn = ks.rsn ∧
        stF.flags = ks.flags ∧ stF.vals = ks.vals ∧ stF.whead = ks.whead ∧
        stF.wtail = ks.wtail := by
      by_cases h : nu.toNat < E.effV <;> simp only [stF, h, ↓reduceIte] <;>
        exact ⟨hst1t_eq.1, hst1t_eq.2.2.2.2.2.1, hst1t_eq.2.2.2.2.2.2.1,
          hst1t_eq.2.2.2.2.2.2.2.1, hst1t_eq.2.2.2.2.2.2.2.2.1,
          hst1t_eq.2.2.2.2.2.2.2.2.2.1, hst1t_eq.2.2.2.2.2.2.2.2.2.2.1⟩
    rw [hgu'_33, Option.getD_some]
    refine k2_hwm_clean_of_range hhwm0' hstF_eq.1 ?_
    rcases hhwm_rel' with ⟨h0, h1⟩ | ⟨h0, h1, h2, _⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1, h2, fun _ _ _ => by
        rw [hstF_eq.2.1, hstF_eq.2.2.1, hstF_eq.2.2.2.1, hstF_eq.2.2.2.2.1,
          hstF_eq.2.2.2.2.2.1, hstF_eq.2.2.2.2.2.2]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hnu_eq :
      (kittenHdrWords st1t)[29]'(by rw [kittenHdrWords_length hsh1t.hdrTail_len]; decide) =
      nu := by rw [ac_hdr29_eq st1t hsh1t.hdrTail_len]; dsimp only [nu]; rw [hnu_same]
  have hfin_stF : ∀ mF, (kittenMem E kPtr stF ⋆ Rfr) mF → Q (true, ()) mF := fun mF hmF => by
    have hstF_fields : stF.max_v = ks.max_v ∧ stF.nv = ks.nv ∧ stF.lvl = 0#32 ∧
        stF.nassump = ks.nassump ∧ stF.assump = ks.assump ∧ stF.trl = ks.trl ∧
        stF.trl_end = ks.trl_end := by
      by_cases h : nu.toNat < E.effV <;> simp only [stF, h, ↓reduceIte] <;>
        exact ⟨hst1t_eq.1, hst1t_eq.2.1, hst1t_eq.2.2.1, hst1t_eq.2.2.2.1, hst1t_eq.2.2.2.2.1,
          hst1t_eq.2.2.2.2.2.2.2.2.2.2.2.1, hst1t_eq.2.2.2.2.2.2.2.2.2.2.2.2⟩
    exact hfinish true stF hmF (hEcap ▸ hinvF) (hstF_fields.1.trans hmv_ks) hsyncF
      hstF_fields.2.2.1 hstF_fields.2.1 hstF_fields.2.2.2.1 hstF_fields.2.2.2.2.1
      (fun h => absurd h (by decide))
      (fun h2 => by rw [hsz1] at h2; exact absurd h2 (by decide))
      hhwm1
      (fun M hM hBM hTM =>
        ⟨hbndF M (by
          have h0 := hM 0 (hsz1 ▸ (by decide : 0 < 1))
          rwa [List.getElem?_eq_getElem h0_xs, Option.getD_some] at h0) hBM,
         by unfold kittenTrailLits at hTM ⊢
            rw [hstF_fields.2.2.2.2.2.1, hstF_fields.2.2.2.2.2.2]; exact hTM⟩)
  have hm2B : K2AddBox E kPtr st1t Rfr m2 := kittenMem_to_k2Analyze hm2
  dsimp only [k2AddSz1TailSub]
  refine ac_wp_ld32 (ac_ld_hdr (i := 29)
    (by rw [kittenHdrWords_length hsh1t.hdrTail_len]; decide) hm2B) rfl ?_
  rw [hnu_eq]
  refine wp_unroll_group fun Ju hJu =>
    ac_jnz_ult (fun hnu_t => ?_) (fun hnu_f => ?_)
  · have hnu_lt : nu.toNat < E.effV := hmv_nat ▸ hnu_t
    have hnu_un : nu.toNat < st1t.units.length := hsh1t.units_len ▸ hnu_lt
    let stU1 : KittenState := { st1t with units := st1t.units.set nu.toNat ks.nc }
    let stU2 : KittenState := { stU1 with hdrTail := st1t.hdrTail.set 4 (nu + 1#32) }
    have hstF_t : stF = stU2 := by dsimp only [stF, stU2, stU1]; simp only [hnu_lt, ↓reduceIte]
    refine ac_wp_st32 (ac_st_units ks.nc hnu_un hm2B) rfl rfl fun mU1 hmU1 =>
      ac_wp_ptr32 (i := 29) rfl <| head_wp_add rfl rfl <|
      ac_wp_st (ac_st_hdr (i := 29) (nu + 1#32)
        (by rw [kittenHdrWords_length (ks := stU1) hsh1t.hdrTail_len]; decide) hmU1 stU2
        (k2a_hdr_set_nunits stU1 (nu + 1#32) hsh1t.hdrTail_len rfl) rfl) rfl fun mF hmF =>
      head_wp_jump rfl rfl <| hJu () mF <| by
        rw [Blocks.get_here]
        exact head_wp_ret rfl <| hfin_stF mF (k2Analyze_to_kittenMem (hstF_t ▸ hmF))
  · have hnu_ge : ¬ nu.toNat < E.effV := Nat.not_lt.mpr (hmv_nat ▸ hnu_f)
    have hstF_f : stF = st1t := by simp only [stF, hnu_ge, ↓reduceIte]
    exact head_wp_jump rfl rfl <| hJu () m2 <| by
      rw [Blocks.get_here]
      exact head_wp_ret rfl <| hfin_stF m2 (hstF_f ▸ hm2)

private def K2HwmScanRel (effV : Nat) (xs : List (BitVec 32)) (hw0 : BitVec 32)
    (xi : Nat) (hw : BitVec 32) : Prop :=
  hw0 = 0xFFFFFFFF#32 ∧ hw = 0xFFFFFFFF#32 ∨
    hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw.toNat ∧ hw.toNat ≤ effV ∧
      ∀ i < xi, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw.toNat

private theorem k2_hwm_scan_init {effV : Nat} {xs : List (BitVec 32)} {hw0 : BitVec 32}
    (hle : hw0 ≠ 0xFFFFFFFF#32 → hw0.toNat ≤ effV) :
    K2HwmScanRel effV xs hw0 0 hw0 := by
  by_cases hff : hw0 = 0xFFFFFFFF#32
  · exact Or.inl ⟨hff, hff⟩
  · exact Or.inr ⟨hff, Nat.le_refl _, hle hff, fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem k2_hwm_scan_bounds {E : KittenSub} (hE : E.Valid) {ks : KittenState}
    {xs : List (BitVec 32)} {sz : BitVec 32} {xi : Nat}
    (hxi : xi ≤ sz.toNat)
    (hsz_lt : sz.toNat < dimacsBound) (hsz_le : sz.toNat ≤ xs.length)
    (hnv_le : ks.nv.toNat ≤ E.effV)
    (hxlits : ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * ks.nv.toNat)
    (hlt : (BitVec.ofNat 32 xi).toNat < sz.toNat) :
    xi < sz.toNat ∧ xi < xs.length ∧ (BitVec.ofNat 32 xi).toNat = xi ∧
    BitVec.ofNat 32 xi + (1 : BitVec 32) = BitVec.ofNat 32 (xi + 1) ∧
    (∀ hxi_xs : xi < xs.length,
      ((xs[xi]'hxi_xs >>> (1 : Nat)) + 1#32).toNat =
        (xs[xi]?.getD 0#32).toNat / 2 + 1 ∧
      ((xs[xi]'hxi_xs >>> (1 : Nat)) + 1#32).toNat ≤ E.effV) := by
  have hev := kittenSub_effV_bounds hE
  have hxi_b : xi < 2 ^ 32 := Nat.lt_trans (Nat.lt_of_le_of_lt hxi hsz_lt) (by decide)
  have hof : (BitVec.ofNat 32 xi).toNat = xi := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxi_b]
  have hxi_lt : xi < sz.toNat := hof ▸ hlt
  have hxi_xs : xi < xs.length := Nat.lt_of_lt_of_le hxi_lt hsz_le
  have hxi1_b : xi + 1 < 2 ^ 32 := Nat.lt_trans (Nat.lt_of_le_of_lt hxi_lt hsz_lt) (by decide)
  have hadd_bv : BitVec.ofNat 32 xi + (1 : BitVec 32) = BitVec.ofNat 32 (xi + 1) :=
    BitVec.eq_of_toNat_eq <| by
      rw [BitVec.toNat_add, hof, show (1 : BitVec 32).toNat = 1 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxi1_b]
  refine ⟨hxi_lt, hxi_xs, hof, hadd_bv, fun hxi_xs' => ?_⟩
  have hxl := hxlits xi hxi_lt
  rw [List.getElem?_eq_getElem hxi_xs', Option.getD_some] at hxl ⊢
  have hdiv : (xs[xi]'hxi_xs').toNat / 2 < E.effV :=
    Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hxl) hnv_le
  have hxv_eq : ((xs[xi]'hxi_xs' >>> (1 : Nat)) + 1#32).toNat = (xs[xi]'hxi_xs').toNat / 2 + 1 := by
    rw [ac_add1 (ac_shr1 _ ▸ hdiv) (Nat.lt_of_le_of_lt hev.2.1 (by decide)), ac_shr1]
  exact ⟨hxv_eq, hxv_eq ▸ hdiv⟩

private theorem k2_hwm_scan_step_lt {effV : Nat} {xs : List (BitVec 32)}
    {hw0 hw cand : BitVec 32} {xi : Nat}
    (hrel : K2HwmScanRel effV xs hw0 xi hw) (hne_hw : hw ≠ 0xFFFFFFFF#32)
    (hlt_hw : hw.toNat < cand.toNat) (hxv_eq : cand.toNat = (xs[xi]?.getD 0#32).toNat / 2 + 1)
    (hxv_le : cand.toNat ≤ effV) :
    K2HwmScanRel effV xs hw0 (xi + 1) cand := by
  rcases hrel with ⟨_, hff⟩ | ⟨h0ne, hlo, _, halt⟩
  · exact absurd hff hne_hw
  · refine Or.inr ⟨h0ne, Nat.le_trans hlo (Nat.le_of_lt hlt_hw), hxv_le, fun i hi => ?_⟩
    by_cases hii : i = xi
    · subst hii; rw [hxv_eq]; exact Nat.le_refl _
    · exact Nat.le_trans (halt i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hii))
        (Nat.le_of_lt hlt_hw)

private theorem k2_hwm_scan_step_ge {effV : Nat} {xs : List (BitVec 32)}
    {hw0 hw cand : BitVec 32} {xi : Nat}
    (hrel : K2HwmScanRel effV xs hw0 xi hw) (hle : cand.toNat ≤ hw.toNat)
    (hxv_eq : cand.toNat = (xs[xi]?.getD 0#32).toNat / 2 + 1) :
    K2HwmScanRel effV xs hw0 (xi + 1) hw := by
  have hhc : (xs[xi]?.getD 0#32).toNat / 2 + 1 ≤ hw.toNat := hxv_eq ▸ hle
  rcases hrel with h1 | ⟨h0ne, hlo, hhi, halt⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h0ne, hlo, hhi, fun i hi => ?_⟩
    by_cases hii : i = xi
    · subst hii; exact hhc
    · exact halt i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hii)

private theorem k2_hwm_scan_step_ff {E : KittenSub} (hE : E.Valid) {xs : List (BitVec 32)}
    {hw0 hw : BitVec 32} {xi : Nat}
    (hrel : K2HwmScanRel E.effV xs hw0 xi hw) (hff : hw = 0xFFFFFFFF#32) :
    K2HwmScanRel E.effV xs hw0 (xi + 1) hw := by
  have hev := kittenSub_effV_bounds hE
  rcases hrel with h1 | ⟨_, _, hhi, _⟩
  · exact Or.inl h1
  · have hlt := Nat.le_trans hhi hev.2.1
    rw [hff] at hlt; exact absurd hlt (by decide)

private def K2GuUpdPost (hp pGu lits_ptr pScr : BitVec 64) (hdrTail : List (BitVec 64))
    (gu xs scr : List (BitVec 32)) (hw : BitVec 32) (R : Mem 64 → Prop) (m1 : Mem 64) : Prop :=
  ∃ gu' : List (BitVec 32),
    gu'.length = 64 ∧ (∀ i < 64, i ≠ 5 → i ≠ 33 → gu'[i]? = gu[i]?) ∧
    gu'[33]? = some hw ∧
    (array (t := i64) (hp + 32#64) hdrTail ⋆
      (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆
        (array (t := i32) pScr scr ⋆ R)))) m1

private theorem k2_gu_upd_ne {hp pGu lits_ptr pScr : BitVec 64} {hdrTail : List (BitVec 64)}
    {gu xs scr : List (BitVec 32)} {miv hw : BitVec 32} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hgu_len : gu.length = 64)
    (hmGu33 : (array (t := i64) (hp + 32#64) hdrTail ⋆
      (array (t := i32) pGu ((gu.set 5 miv).set 33 hw) ⋆
        (array (t := i32) lits_ptr xs ⋆ (array (t := i32) pScr scr ⋆ R)))) m1) :
    K2GuUpdPost hp pGu lits_ptr pScr hdrTail gu xs scr hw R m1 :=
  ⟨(gu.set 5 miv).set 33 hw, by simp only [List.length_set, hgu_len],
    fun _ _ h5 h33 => by
      rw [List.getElem?_set_ne (Ne.symm h33), List.getElem?_set_ne (Ne.symm h5)],
    List.getElem?_set_self (by rw [List.length_set, hgu_len]; decide), hmGu33⟩

private theorem k2_gu_upd_ff {E : KittenSub} (hE : E.Valid)
    {hp pGu lits_ptr pScr : BitVec 64} {hdrTail : List (BitVec 64)}
    {gu xs scr : List (BitVec 32)} {hw0 miv hw : BitVec 32} {sz : BitVec 32}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hgu_len : gu.length = 64) (hgu33_lt : 33 < gu.length) (hhw0_def : hw0 = gu[33])
    (hrel : K2HwmScanRel E.effV xs hw0 sz.toNat hw) (hff : hw = 0xFFFFFFFF#32)
    (hmGu5 : (array (t := i64) (hp + 32#64) hdrTail ⋆
      (array (t := i32) pGu (gu.set 5 miv) ⋆
        (array (t := i32) lits_ptr xs ⋆ (array (t := i32) pScr scr ⋆ R)))) m1) :
    K2GuUpdPost hp pGu lits_ptr pScr hdrTail gu xs scr hw R m1 := by
  have hev := kittenSub_effV_bounds hE
  have hhw0_ff : hw0 = 0xFFFFFFFF#32 := by
    rcases hrel with ⟨h0, _⟩ | ⟨_, _, hhi, _⟩
    · exact h0
    · have hlt := Nat.le_trans hhi hev.2.1; rw [hff] at hlt; exact absurd hlt (by decide)
  have hgu5_33 : (gu.set 5 miv)[33]? = some hw0 := by
    rw [List.getElem?_set_ne (by decide), List.getElem?_eq_getElem hgu33_lt, ← hhw0_def]
  exact ⟨gu.set 5 miv, List.length_set.trans hgu_len,
    fun _ _ h5 _ => List.getElem?_set_ne (Ne.symm h5),
    by rw [hgu5_33, hhw0_ff, hff], hmGu5⟩

private theorem k2_add_sz1_pre_bounds {E : KittenSub} (hE : E.Valid) {P : (Nat → Bool) → Prop}
    {ks : KittenState} {sz : BitVec 32}
    (hcl : KittenClausesOk E P ks) (hsz_eq1 : sz = 1#32)
    (hnl : ks.nc.toNat < E.mc32.toNat) (hnot : (ks.alen + 1#32).toNat ≤ ks.acap.toNat) :
    sz.toNat = 1 ∧ ks.nc.toNat < E.maxCl ∧ ks.alen.toNat + 1 ≤ E.acap := by
  have hac_b := kittenSub_acap_bounds hE
  have hsz1 : sz.toNat = 1 := by rw [hsz_eq1]; rfl
  have hnc_lt : ks.nc.toNat < E.maxCl := kittenSub_mc32_toNat hE ▸ hnl
  have hca1 : ks.acap.toNat = E.acap := by
    rw [hcl.acap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hac_b.2 (by decide))]
  have hal1 : (ks.alen + 1#32).toNat = ks.alen.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_succ hcl.alen_le)
        (Nat.lt_trans (Nat.succ_lt_succ hac_b.2) (by decide)))]
  exact ⟨hsz1, hnc_lt, hca1 ▸ hal1 ▸ hnot⟩

private theorem k2_add_ge2_pre_bounds {E : KittenSub} (hE : E.Valid) {P : (Nat → Bool) → Prop}
    {ks : KittenState} {sz : BitVec 32}
    (hcl : KittenClausesOk E P ks)
    (h0 : sz ≠ 0#32) (h1 : sz ≠ 1#32) (hmax : sz.toNat ≤ 16383)
    (hnl : ks.nc.toNat < E.mc32.toNat) (hnot : (ks.alen + sz).toNat ≤ ks.acap.toNat) :
    2 ≤ sz.toNat ∧ sz.toNat ≤ 16383 ∧ ks.nc.toNat < E.maxCl ∧
    ks.alen.toNat + sz.toNat ≤ E.acap := by
  have hac_b := kittenSub_acap_bounds hE
  have hsz_pos : 1 ≤ sz.toNat := Nat.pos_of_ne_zero fun h => h0 (BitVec.eq_of_toNat_eq h)
  have hsz2 : 2 ≤ sz.toNat :=
    Nat.lt_of_le_of_ne hsz_pos fun h => h1 (BitVec.eq_of_toNat_eq h.symm)
  have hnc_lt : ks.nc.toNat < E.maxCl := kittenSub_mc32_toNat hE ▸ hnl
  have hca1 : ks.acap.toNat = E.acap := by
    rw [hcl.acap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hac_b.2 (by decide))]
  have hal_sz : (ks.alen + sz).toNat = ks.alen.toNat + sz.toNat := by
    rw [BitVec.toNat_add,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hcl.alen_le hmax)
        (Nat.lt_trans (Nat.add_lt_add_right hac_b.2 16383) (by decide)))]
  exact ⟨hsz2, hmax, hnc_lt, hca1 ▸ hal_sz ▸ hnot⟩

private theorem k2_add_scratch_mem {pScr hp pGu lits_ptr kPtr : BitVec 64}
    {L : KittenLayout} {ks : KittenState} {E : KittenSub}
    {hdrTail : List (BitVec 64)} {scr gu' xs : List (BitVec 32)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hL : L.Valid) (hscr_len' : scr.length = L.scrLen)
    (hks_def : ks = kittenStateOfScratch L scr)
    (hE_def : E = kittenSubOf L ks.max_v.toNat)
    (hkPtr_def : kPtr = L.kPtr pScr)
    (hm1 : (array (t := i64) (hp + 32#64) hdrTail ⋆
      (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆
        (array (t := i32) pScr scr ⋆ R)))) m1) :
    (kittenMem E kPtr ks ⋆
      (array (t := i32) pScr (scr.take L.k6Base) ⋆
        (array (t := i64) (hp + 32#64) hdrTail ⋆
          (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆ R))))) m1 := by
  have h_scr : array (t := i32) pScr scr =
      (array (t := i32) pScr (scr.take L.k6Base) ⋆ kittenMem E kPtr ks) := by
    rw [hkPtr_def, hE_def, hks_def]; exact array_scratch_eq_kitten (p := pScr) hL hscr_len'
  have hm1' := ac_perm_scr hm1
  rw [h_scr] at hm1'
  exact ac_perm_k2 hm1'

private def K2AddFinish (L : KittenLayout) (E : KittenSub) (P : (Nat → Bool) → Prop)
    (kPtr : BitVec 64) (ks : KittenState) (xs gu' : List (BitVec 32)) (sz : BitVec 32)
    (Rfr : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (ks' : KittenState) {m' : Mem 64},
    (kittenMem E kPtr ks' ⋆ Rfr) m' →
    KittenInv L P ks' → ks'.max_v = E.mv32 →
    KittenTrailSynced ks' → ks'.lvl = 0#32 → ks'.nv = ks.nv →
    ks'.nassump = ks.nassump → ks'.assump = ks.assump →
    (ok = false → ks' = ks) →
    (2 ≤ sz.toNat → ks'.trl_end = ks.trl_end ∧
      ks'.prop = ks.prop ∧ ks'.unass = ks.unass ∧
      ks'.incons = ks.incons) →
    KittenHwmClean L (gu'[33]?.getD 0#32) ks' →
    (∀ M, (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * M) →
      KittenLitsBounded M ks →
      (∀ l ∈ kittenTrailLits ks, l < 2 * M) →
      KittenLitsBounded M ks' ∧ (∀ l ∈ kittenTrailLits ks', l < 2 * M)) →
    Q (ok, ()) m'

private theorem k2_add_unpack_pre {P : (Nat → Bool) → Prop} {cap pScr pGu : BitVec 64}
    {hdrTail : List (BitVec 64)} {gu scr xs : List (BitVec 32)} {sz : BitVec 32}
    {L : KittenLayout} {ks : KittenState} {E : KittenSub}
    (hpre : KittenAddClauseFullPre P cap pScr pGu hdrTail gu scr xs sz)
    (hL_def : L = kittenLayoutOfCap cap.toNat)
    (hks_def : ks = kittenStateOfScratch L scr)
    (hE_def : E = kittenSubOf L ks.max_v.toNat) :
    L.Valid ∧ E.Valid ∧ E.cap = L ∧
    KittenInv L P ks ∧ KittenInv E.cap P ks ∧ KittenTrailSynced ks ∧ ks.lvl = 0#32 ∧
    (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * ks.nv.toNat) ∧
    ks.ShapesOk E ∧ KittenClausesOk E P ks ∧ ks.max_v = E.mv32 ∧ ks.max_cl = E.mc32 ∧
    ks.nv.toNat ≤ E.effV ∧ 33 < gu.length ∧ 5 < gu.length ∧
    scr.length = L.scrLen ∧
    (BitVec.ofNat 64 (kittenMaxVars cap.toNat)).setWidth 32 = L.mv32 ∧
    hdrTail[50]'(by rw [hpre.hdr_len]; decide) = pGu ∧
    hdrTail[111]'(by rw [hpre.hdr_len]; decide) = pScr ∧
    hdrTail[112]'(by rw [hpre.hdr_len]; decide) = cap := by
  have hL : L.Valid := hL_def ▸ kittenLayoutOfCap_valid hpre.scr_ge hpre.scr_lt
  have hE : E.Valid := hE_def ▸ kittenSubOf_valid hL ks.max_v.toNat
  have hEcap : E.cap = L := hE_def ▸ kittenSubOf_cap L ks.max_v.toNat
  have hinvL : KittenInv L P ks := by rw [hks_def, hL_def]; exact hpre.inv
  have hsync : KittenTrailSynced ks := by rw [hks_def, hL_def]; exact hpre.sync
  have hlvl0 : ks.lvl = 0#32 := by rw [hks_def, hL_def]; exact hpre.lvl_zero
  have hxlits : ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * ks.nv.toNat := by
    rw [hks_def, hL_def]; exact hpre.xs_lt
  have hsh : ks.ShapesOk E := hE_def ▸ hinvL.shapes
  have hcl : KittenClausesOk E P ks := hE_def ▸ hinvL.clauses
  have hL_scr : L.scrLen = cap.toNat := hL_def ▸ kittenLayoutOfCap_scrLen hpre.scr_ge
  refine ⟨hL, hE, hEcap, hinvL, hEcap ▸ hinvL, hsync, hlvl0, hxlits,
    hsh, hcl, hcl.max_v_eq, hcl.max_cl_eq, hcl.nv_le,
    by rw [hpre.gu_len]; decide, by rw [hpre.gu_len]; decide,
    hpre.scr_len.trans hL_scr.symm, hL_def ▸ kittenHdr_mv32_eq hpre.scr_ge, ?_, ?_, ?_⟩
  · have := hpre.hdr_gu
    rwa [List.getElem?_eq_getElem (by rw [hpre.hdr_len]; decide), Option.some.injEq] at this
  · have := hpre.hdr_scr
    rwa [List.getElem?_eq_getElem (by rw [hpre.hdr_len]; decide), Option.some.injEq] at this
  · have := hpre.hdr_cap
    rwa [List.getElem?_eq_getElem (by rw [hpre.hdr_len]; decide), Option.some.injEq] at this

private theorem k2_add_sz1_store_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {kPtr lits_ptr : BitVec 64} {ks : KittenState}
    {xs : List (BitVec 32)} {Rother : Mem 64 → Prop} {m1 : Mem 64}
    {cont : BitVec 64 → Expr Val Cont [.bool]}
    (hE : E.Valid) (hsh : ks.ShapesOk E) (hnc_lt : ks.nc.toNat < E.maxCl)
    (hfit : ks.alen.toNat + 1 ≤ E.acap) (h0_xs : 0 < xs.length)
    (hmAdd : K2AddBox E kPtr ks (array (t := i32) lits_ptr xs ⋆ Rother) m1)
    (hcont : ∀ m_s,
      (kittenMem E kPtr
        { ks with
          arena := ks.arena.set ks.alen.toNat xs[0]
          alen := ks.alen + 1#32
          clOff := ks.clOff.set ks.nc.toNat ks.alen
          clSz := ks.clSz.set ks.nc.toNat 1#32
          nc := ks.nc + 1#32 } ⋆ (array (t := i32) lits_ptr xs ⋆ Rother)) m_s →
      wp Γ Q X (cont (kPtr + BitVec.ofNat 64 (4 * E.oUnits))) m_s) :
    wp Γ Q X (k2AddSz1StoreSub lits_ptr kPtr E.mv32 E.mc32 ks.nc ks.alen cont) m1 := by
  have hal_ar : ks.alen.toNat < ks.arena.length := hsh.arena_len ▸ Nat.lt_of_succ_le hfit
  have hnc_co : ks.nc.toNat < ks.clOff.length := hsh.clOff_len ▸ hnc_lt
  have hnc_cs : ks.nc.toNat < ks.clSz.length := hsh.clSz_len ▸ hnc_lt
  let st1 : KittenState := { ks with arena := ks.arena.set ks.alen.toNat xs[0] }
  let st2 : KittenState := { st1 with alen := ks.alen + 1#32 }
  let st3 : KittenState := { st2 with clOff := ks.clOff.set ks.nc.toNat ks.alen }
  let st4 : KittenState := { st3 with clSz := ks.clSz.set ks.nc.toNat 1#32 }
  let st5 : KittenState := { st4 with nc := ks.nc + 1#32 }
  dsimp only [k2AddSz1StoreSub]
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_lshr_imm (c := 1) rfl rfl <|
    head_wp_add rfl rfl <| head_wp_shl_imm (c := 2) rfl rfl <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_shl_imm (c := 1) rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl ?_
  dsimp only [Arg.val, Prod.fst]
  rw [k2a_ptr_cloff kPtr hE, k1_ptr_clsz_step kPtr hE,
    k1_ptr_units_step kPtr hE, k1_ptr_arena_step kPtr hE]
  exact ac_wp_ptr32 rfl <|
    ac_wp_ld32_s (ac_ld_xs_box h0_xs hmAdd) (by decide) <|
    ac_wp_st (ac_st_arena xs[0] hal_ar hmAdd) rfl fun mA hmA =>
    ac_wp_ptr32 (i := 13) rfl <| head_wp_add rfl rfl <|
    ac_wp_st (ac_st_hdr (i := 13) (ks.alen + 1#32) (ac_hdr_lt25 st1 (by decide)) hmA st2 rfl rfl)
      rfl fun mB hmB =>
    ac_wp_st32 (ac_st_clOff (ks := st2) ks.alen hnc_co hmB) rfl rfl fun mC hmC =>
    ac_wp_st32 (ac_st_clSz (ks := st3) 1#32 hnc_cs hmC) rfl rfl fun mD hmD =>
    ac_wp_ptr32 (i := 1) rfl <| head_wp_add rfl rfl <|
    ac_wp_st (ac_st_hdr (i := 1) (ks.nc + 1#32) (ac_hdr_lt25 st4 (by decide)) hmD st5 rfl rfl)
      rfl fun mE hmE => hcont mE (k2Analyze_to_kittenMem hmE)

private theorem k2_add_dispatch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp lits_ptr cap pScr pGu : BitVec 64} {sz hw0 hw : BitVec 32}
    {P : (Nat → Bool) → Prop} {hdrTail : List (BitVec 64)}
    {gu scr xs gu' : List (BitVec 32)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {L : KittenLayout} {ks : KittenState} {E : KittenSub}
    {cont1 cont2 : BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      Expr Val Cont [.bool]}
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hpre : KittenAddClauseFullPre P cap pScr pGu hdrTail gu scr xs sz)
    (hL_def : L = kittenLayoutOfCap cap.toNat)
    (hks_def : ks = kittenStateOfScratch L scr)
    (hE_def : E = kittenSubOf L ks.max_v.toNat)
    (hhw0_def : hw0 = gu[33]'(by rw [hpre.gu_len]; decide))
    (hrel' : K2HwmScanRel E.effV xs hw0 sz.toNat hw)
    (hgu'_len : gu'.length = 64)
    (hgu_other : ∀ i < 64, i ≠ 5 → i ≠ 33 → gu'[i]? = gu[i]?)
    (hgu'_33 : gu'[33]? = some hw)
    (hm1 : (array (t := i64) (hp + 32#64) hdrTail ⋆
      (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆
        (array (t := i32) pScr scr ⋆ R)))) m1)
    (hQ : ∀ (ok : Bool) (gu' scr' : List (BitVec 32)) (m' : Mem 64),
      KittenAddClauseFullPost P cap gu scr xs gu' scr' sz ok →
      (array (t := i64) (hp + 32#64) hdrTail ⋆ array (t := i32) pScr scr' ⋆
        array (t := i32) pGu gu' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' →
      Q (ok, ()) m')
    (hcont1 :
      let Rfr := array (t := i32) pScr (scr.take L.k6Base) ⋆
        (array (t := i64) (hp + 32#64) hdrTail ⋆
          (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆ R)))
      let Rother := array (t := i32) pScr (scr.take L.k6Base) ⋆
        (array (t := i64) (hp + 32#64) hdrTail ⋆ (array (t := i32) pGu gu' ⋆ R))
      sz.toNat = 1 → ks.nc.toNat < E.maxCl → ks.alen.toNat + 1 ≤ E.acap →
      K2AddBox E (L.kPtr pScr) ks (array (t := i32) lits_ptr xs ⋆ Rother) m1 →
      K2AddFinish L E P (L.kPtr pScr) ks xs gu' sz Rfr Q →
      wp Γ Q X (cont1 (L.kPtr pScr) E.mv32 E.mc32 ks.nc ks.alen) m1)
    (hcont2 :
      let Rfr := array (t := i32) pScr (scr.take L.k6Base) ⋆
        (array (t := i64) (hp + 32#64) hdrTail ⋆
          (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆ R)))
      let Rother := array (t := i32) pScr (scr.take L.k6Base) ⋆
        (array (t := i64) (hp + 32#64) hdrTail ⋆ (array (t := i32) pGu gu' ⋆ R))
      2 ≤ sz.toNat → sz.toNat ≤ 16383 → ks.nc.toNat < E.maxCl →
      ks.alen.toNat + sz.toNat ≤ E.acap →
      (kittenMem E (L.kPtr pScr) ks ⋆ (array (t := i32) lits_ptr xs ⋆ Rother)) m1 →
      K2AddFinish L E P (L.kPtr pScr) ks xs gu' sz Rfr Q →
      wp Γ Q X (cont2 (L.kPtr pScr) E.mv32 E.mc32 ks.nc ks.alen) m1) :
    wp Γ Q X (k2AddDispatchSub hp sz cont1 cont2) m1 := by
  obtain ⟨hL, hE, _hEcap, hinvL, _hinvE, hsync, hlvl0, _hxlits, hsh, hcl, hmv_ks, hmc_ks,
    _hnv_le, hgu33_lt, _hgu5_lt, hscr_len', hmv32, _hpGu_eq, hpScr_eq, hcap_eq⟩ :=
    k2_add_unpack_pre hpre hL_def hks_def hE_def
  have hhwm0' : KittenHwmClean L hw0 ks := by
    have hh := hpre.hwmClean
    rw [List.getElem?_eq_getElem hgu33_lt, Option.getD_some] at hh
    rwa [hhw0_def, hks_def, hL_def]
  have hcap_ld := ac_ld_hdr64 (off := 928#64) (i := 112) (by rw [BitVec.add_assoc]; rfl)
    (by rw [hpre.hdr_len]; decide) hm1
  have hscr_ld := ac_ld_hdr64 (off := 920#64) (i := 111) (by rw [BitVec.add_assoc]; rfl)
    (by rw [hpre.hdr_len]; decide) hm1
  dsimp only [k2AddDispatchSub]
  refine ac_wp_ld64_off hcap_ld ?_
  rw [hcap_eq]
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hMaxV
  dsimp only [kittenMaxVarsSpec]
  refine head_wp_trunc rfl (by decide) ?_
  dsimp only [Arg.val, Prod.fst]
  rw [hmv32]
  refine ac_jnz_eq_i
    (fun h0 => False.elim <| by
      have h0' := congrArg BitVec.toNat h0
      rw [kittenLayout_mv32_toNat hL, show (0 : BitVec 32).toNat = 0 from rfl] at h0'
      have h512 := hL.1; rw [h0'] at h512; exact absurd h512 (by decide))
    (fun _ => ?_)
  refine ac_wp_ld64_off hscr_ld <|
    head_wp_shl_imm (c := 1) rfl rfl <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl ?_
  dsimp only [Arg.val, Prod.fst]
  rw [hpScr_eq, show (L.mv32 <<< (1 : Nat)) = (L.mv32 <<< OfNat.ofNat 1) from rfl,
    k1_flip_kPtr_eq_c0 L hL pScr]
  obtain ⟨kPtr, hkPtr_def⟩ : ∃ kPtr, kPtr = L.kPtr pScr := ⟨_, rfl⟩
  rw [← hkPtr_def]
  let Rfr := array (t := i32) pScr (scr.take L.k6Base) ⋆
    (array (t := i64) (hp + 32#64) hdrTail ⋆
      (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆ R)))
  let Rother := array (t := i32) pScr (scr.take L.k6Base) ⋆
    (array (t := i64) (hp + 32#64) hdrTail ⋆ (array (t := i32) pGu gu' ⋆ R))
  have hhwm_rel' : hw0 = 0xFFFFFFFF#32 ∧ hw = 0xFFFFFFFF#32 ∨
      hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw.toNat ∧ hw.toNat ≤ ks.max_v.toNat ∧
      ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw.toNat := by
    rw [hmv_ks, kittenSub_mv32_toNat hE]; exact hrel'
  have hfinish : K2AddFinish L E P kPtr ks xs gu' sz Rfr Q := by
    subst hkPtr_def; subst hE_def; subst hks_def; subst hL_def
    exact k2_add_finish hpre hgu'_len hgu_other hgu'_33 hhw0_def hhwm_rel' hQ
  have hhwm_id := k2_add_clause_hwm_id hgu'_33 hhwm0' hhwm_rel'
  have hmK0 : (kittenMem E kPtr ks ⋆ Rfr) m1 :=
    k2_add_scratch_mem hL hscr_len' hks_def hE_def hkPtr_def hm1
  have hmK' : (kittenMem E kPtr ks ⋆ (array (t := i32) lits_ptr xs ⋆ Rother)) m1 :=
    ac_perm_xs_in hmK0
  have hmAdd : K2AddBox E kPtr ks (array (t := i32) lits_ptr xs ⋆ Rother) m1 :=
    kittenMem_to_k2Analyze hmK'
  have hretFalse : Q (false, ()) m1 :=
    hfinish false ks hmK0 hinvL hmv_ks hsync hlvl0 rfl rfl rfl (fun _ => rfl)
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩) hhwm_id (fun _ _ hB hT => ⟨hB, hT⟩)
  clear hm1 hmK0
  have h21 : (kittenHdrWords ks)[21]'(ac_hdr_lt25 ks (by decide)) = E.mv32 := hmv_ks
  have h23 : (kittenHdrWords ks)[23]'(ac_hdr_lt25 ks (by decide)) = E.mc32 := hmc_ks
  refine ac_wp_ld32 (ac_ld_hdr (i := 21) (ac_hdr_lt25 ks (by decide)) hmAdd) rfl <|
    ac_wp_ld32 (ac_ld_hdr (i := 23) (ac_hdr_lt25 ks (by decide)) hmAdd) rfl ?_
  rw [h21, h23]
  refine ac_jnz_eq_i (fun hsz0_bv => ?_) (fun hsz_ne0 => ?_)
  · have hsz0 : sz.toNat = 0 := by rw [hsz0_bv]; rfl
    have hunsat : ∀ β, ¬ P β :=
      kittenSemEntails_unsat_of_nil (by have he := hpre.entails; rwa [hsz0] at he)
    let stInc : KittenState := { ks with incons := 1#32 }
    refine ac_wp_st32 (ac_st_hdr (i := 6) 1#32 (ac_hdr_lt25 ks (by decide)) hmAdd stInc rfl rfl)
      rfl rfl fun mInc hmInc => ?_
    apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hAddTicks
    refine ⟨E, stInc, array (t := i32) lits_ptr xs ⋆ Rother, hE, { hsh with },
      k2Analyze_to_kittenMem hmInc, fun tk' m2 hm2 => ?_⟩
    dsimp only
    exact head_wp_ret rfl <| hfinish true { ks with incons := 1#32, ticks := tk' }
      (ac_perm_xs_out hm2)
      (kittenAddTicks_preserves_inv (kittenSetIncons_preserves_inv hinvL hunsat) tk')
      hmv_ks hsync hlvl0 rfl rfl rfl (fun h => absurd h (by decide))
      (fun h2 => by rw [hsz0] at h2; exact absurd h2 (by decide))
      hhwm_id (fun _ _ hB hT => ⟨hB, hT⟩)
  · refine ac_jnz_eq_i (fun hsz1_bv => ?_) (fun hsz_ne1 => ?_)
    · refine ac_wp_ld32 (ac_ld_hdr (i := 1) (ac_hdr_lt25 ks (by decide)) hmAdd) rfl <|
        ac_wp_ld32 (ac_ld_hdr (i := 13) (ac_hdr_lt25 ks (by decide)) hmAdd) rfl <|
        ac_jnz_uge (fun _ => head_wp_ret rfl hretFalse) fun hnl =>
        head_wp_add rfl rfl <|
        ac_wp_ld32 (ac_ld_hdr (i := 14) (ac_hdr_lt25 ks (by decide)) hmAdd) rfl <|
        ac_jnz_ugt (fun _ => head_wp_ret rfl hretFalse) fun hnot => ?_
      obtain ⟨hsz1, hnc_lt, hfit⟩ := k2_add_sz1_pre_bounds hE hcl hsz1_bv hnl hnot
      subst hkPtr_def
      exact hcont1 hsz1 hnc_lt hfit hmAdd hfinish
    · refine ac_wp_ld32 (ac_ld_hdr (i := 1) (ac_hdr_lt25 ks (by decide)) hmAdd) rfl <|
        ac_wp_ld32 (ac_ld_hdr (i := 13) (ac_hdr_lt25 ks (by decide)) hmAdd) rfl <|
        ac_jnz_uge (fun _ => head_wp_ret rfl hretFalse) fun hnl =>
        ac_jnz_ugt_i (fun _ => head_wp_ret rfl hretFalse) fun hmax =>
        head_wp_add rfl rfl <|
        ac_wp_ld32 (ac_ld_hdr (i := 14) (ac_hdr_lt25 ks (by decide)) hmAdd) rfl <|
        ac_jnz_ugt (fun _ => head_wp_ret rfl hretFalse) fun hnot => ?_
      obtain ⟨hsz2, hsz_max, hnc_lt, hfit⟩ :=
        k2_add_ge2_pre_bounds hE hcl hsz_ne0 hsz_ne1 hmax hnl hnot
      subst hkPtr_def
      exact hcont2 hsz2 hsz_max hnc_lt hfit hmK' hfinish

private theorem k2_add_post_gu {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp lits_ptr cap pScr pGu : BitVec 64} {sz hw0 hw : BitVec 32}
    {P : (Nat → Bool) → Prop} {hdrTail : List (BitVec 64)}
    {gu scr xs gu' : List (BitVec 32)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    (hpre : KittenAddClauseFullPre P cap pScr pGu hdrTail gu scr xs sz)
    (hhw0_def : hw0 = gu[33]'(by rw [hpre.gu_len]; decide))
    (hrel : K2HwmScanRel
      (kittenSubOf (kittenLayoutOfCap cap.toNat)
        (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).max_v.toNat).effV
      xs hw0 sz.toNat hw)
    (hgu'_len : gu'.length = 64)
    (hgu_other : ∀ i < 64, i ≠ 5 → i ≠ 33 → gu'[i]? = gu[i]?)
    (hgu'_33 : gu'[33]? = some hw)
    (hm1 : (array (t := i64) (hp + 32#64) hdrTail ⋆
      (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆
        (array (t := i32) pScr scr ⋆ R)))) m1)
    (hQ : ∀ (ok : Bool) (gu' scr' : List (BitVec 32)) (m' : Mem 64),
      KittenAddClauseFullPost P cap gu scr xs gu' scr' sz ok →
      (array (t := i64) (hp + 32#64) hdrTail ⋆ array (t := i32) pScr scr' ⋆
        array (t := i32) pGu gu' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (k2AddPostGuSub hp lits_ptr sz) m1 := by
  obtain ⟨L, hL_def⟩ : ∃ L, L = kittenLayoutOfCap cap.toNat := ⟨_, rfl⟩
  obtain ⟨ks, hks_def⟩ : ∃ ks, ks = kittenStateOfScratch L scr := ⟨_, rfl⟩
  obtain ⟨E, hE_def⟩ : ∃ E, E = kittenSubOf L ks.max_v.toNat := ⟨_, rfl⟩
  obtain ⟨kPtr, hkPtr_def⟩ : ∃ kPtr, kPtr = L.kPtr pScr := ⟨_, rfl⟩
  let Rother := array (t := i32) pScr (scr.take L.k6Base) ⋆
    (array (t := i64) (hp + 32#64) hdrTail ⋆ (array (t := i32) pGu gu' ⋆ R))
  obtain ⟨_hL, hE, hEcap, _hinvL, hinvE, hsync, hlvl0, hxlits, hsh, _hcl, hmv_ks, hmc_ks,
    _hnv_le, hgu33_lt, _⟩ := k2_add_unpack_pre hpre hL_def hks_def hE_def
  have hrel' : K2HwmScanRel E.effV xs hw0 sz.toNat hw := by
    rw [hE_def, hks_def, hL_def]; exact hrel
  have hhwm0' : KittenHwmClean L hw0 ks := by
    have hh := hpre.hwmClean
    rw [List.getElem?_eq_getElem hgu33_lt, Option.getD_some] at hh
    rwa [hhw0_def, hks_def, hL_def]
  have hhwm_rel' : hw0 = 0xFFFFFFFF#32 ∧ hw = 0xFFFFFFFF#32 ∨
      hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw.toNat ∧ hw.toNat ≤ ks.max_v.toNat ∧
      ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw.toNat := by
    rw [hmv_ks, kittenSub_mv32_toNat hE]; exact hrel'
  rw [k2AddDispatchSub_eq]
  refine k2_add_dispatch_wp hMaxV hAddTicks hpre hL_def hks_def hE_def hhw0_def hrel'
    hgu'_len hgu_other hgu'_33 hm1 hQ
    (fun hsz1 hnc_lt hfit hmAdd hfinish => ?_)
    (fun hsz2 hsz_max hnc_lt hfit hmK' hfinish => ?_)
  · rw [← hkPtr_def] at hmAdd hfinish ⊢
    clear hm1
    have h0_xs : 0 < xs.length := Nat.lt_of_lt_of_le (hsz1 ▸ (by decide : 0 < 1)) hpre.sz_le
    have hxl0 : xs[0].toNat < 2 * ks.nv.toNat := by
      have := hxlits 0 (hsz1 ▸ (by decide : 0 < 1))
      rwa [List.getElem?_eq_getElem h0_xs, Option.getD_some] at this
    have ht1 : (xs.take sz.toNat).map BitVec.toNat = [xs[0].toNat] := by
      rw [hsz1]; cases xs with
      | nil => exact absurd h0_xs (Nat.lt_irrefl 0)
      | cons _ _ => rfl
    refine wp_congr_expr
      (e₂ := k2AddSz1StoreSub lits_ptr kPtr E.mv32 E.mc32 ks.nc ks.alen fun pUnits =>
        Expr.call (V := Val) (as := [i64, i64]) (bs := []) "kitten_add_ticks"
          (Arg.var kPtr, Arg.imm 1, ()) fun _ =>
          k2AddSz1TailSub kPtr E.mv32 ks.nc pUnits)
      (by dsimp only [k2AddSz1StoreSub, k2AddSz1TailSub]) ?_
    refine k2_add_sz1_store_wp hE hsh hnc_lt hfit h0_xs hmAdd fun m_s hm1_k => ?_
    let st1 : KittenState :=
      { ks with
        arena := ks.arena.set ks.alen.toNat xs[0]
        alen := ks.alen + 1#32
        clOff := ks.clOff.set ks.nc.toNat ks.alen
        clSz := ks.clSz.set ks.nc.toNat 1#32
        nc := ks.nc + 1#32 }
    have hsh1 : st1.ShapesOk E :=
      { hsh with
        clOff_len := List.length_set.trans hsh.clOff_len
        clSz_len := List.length_set.trans hsh.clSz_len
        arena_len := List.length_set.trans hsh.arena_len }
    apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hAddTicks
    refine ⟨E, st1, array (t := i32) lits_ptr xs ⋆ Rother,
      hE, hsh1, hm1_k, fun tk' m2 hm2 => ?_⟩
    dsimp only
    let st1t : KittenState := { st1 with ticks := tk' }
    clear hm1_k hmAdd
    obtain ⟨hinv1, hsync1, hbnd1⟩ :=
      kittenAddClause_sz1_preserves hE hinvE hmv_ks hsync hnc_lt hfit hxl0 (ht1 ▸ hpre.entails)
    exact k2_add_clause_sz1_tail (st1t := st1t) hE hEcap hmv_ks
      { hsh1 with } rfl ⟨rfl, rfl, hlvl0, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩ hsz1 h0_xs hgu'_33
      hhwm0' hhwm_rel' hinv1 hsync1 hbnd1 (ac_perm_xs_out hm2) hfinish
  · rw [← hkPtr_def] at hmK' hfinish ⊢
    clear hm1
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_lshr_imm (c := 1) rfl rfl <|
      head_wp_add rfl rfl <| head_wp_shl_imm (c := 2) rfl rfl <| head_wp_add rfl rfl <|
      head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_mul rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
      head_wp_add rfl rfl ?_
    dsimp only [Arg.val, Prod.fst]
    rw [k2a_ptr_cloff kPtr hE, k1_ptr_clsz_step kPtr hE, k1_ptr_arena_step kPtr hE]
    exact k2_add_clause_ge2 hAddTicks hWatch hE hinvE hmv_ks hmc_ks hsync hlvl0 hnc_lt hsz2
      hsz_max hpre.sz_le hfit hxlits hpre.entails hgu'_33 (hEcap ▸ hhwm0') hhwm_rel' hmK'
      (fun ok ks' m' hm' hi' hmv' hsy' hlv' hnv' hna' has' hne' hge' hhw' =>
        hfinish ok ks' (ac_perm_xs_out hm')
          (hEcap ▸ hi') hmv' hsy' hlv' hnv' hna' has' hne' hge' (hEcap ▸ hhw'))

private theorem k2_add_gu_scan_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp lits_ptr cap pScr pGu : BitVec 64} {sz hw0 : BitVec 32}
    {P : (Nat → Bool) → Prop} {hdrTail : List (BitVec 64)}
    {gu scr xs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont [.bool]}
    (hpre : KittenAddClauseFullPre P cap pScr pGu hdrTail gu scr xs sz)
    (hhw0_def : hw0 = gu[33]'(by rw [hpre.gu_len]; decide))
    (hm : (array (t := i64) (hp + 32#64) hdrTail ⋆ array (t := i32) pScr scr ⋆
      array (t := i32) pGu gu ⋆ array (t := i32) lits_ptr xs ⋆ R) m)
    (hcont : ∀ hw m1,
      K2HwmScanRel
        (kittenSubOf (kittenLayoutOfCap cap.toNat)
          (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).max_v.toNat).effV
        xs hw0 sz.toNat hw →
      K2GuUpdPost hp pGu lits_ptr pScr hdrTail gu xs scr hw R m1 →
      wp Γ Q X cont m1) :
    wp Γ Q X (k2AddGuScanSub hp lits_ptr sz cont) m := by
  obtain ⟨L, hL_def⟩ : ∃ L, L = kittenLayoutOfCap cap.toNat := ⟨_, rfl⟩
  obtain ⟨ks, hks_def⟩ : ∃ ks, ks = kittenStateOfScratch L scr := ⟨_, rfl⟩
  obtain ⟨E, hE_def⟩ : ∃ E, E = kittenSubOf L ks.max_v.toNat := ⟨_, rfl⟩
  obtain ⟨_hL, hE, _hEcap, _hinvL, _hinvE, _hsync, _hlvl0, hxlits, _hsh, _hcl, hmv_ks, _hmc_ks,
    hnv_le, hgu33_lt, hgu5_lt, _hscr_len', _hmv32, hpGu_eq, _hpScr_eq, _hcap_eq⟩ :=
    k2_add_unpack_pre hpre hL_def hks_def hE_def
  obtain ⟨miv0, hmiv0_def⟩ : ∃ miv0, miv0 = gu[5] := ⟨_, rfl⟩
  have hhwm0' : KittenHwmClean L hw0 ks := by
    have hh := hpre.hwmClean
    rw [List.getElem?_eq_getElem hgu33_lt, Option.getD_some] at hh
    rwa [hhw0_def, hks_def, hL_def]
  have hm_top : (array (t := i64) (hp + 32#64) hdrTail ⋆
      (array (t := i32) pGu gu ⋆ (array (t := i32) lits_ptr xs ⋆
        (array (t := i32) pScr scr ⋆ R)))) m := ac_perm_in hm
  clear hm
  have hhw0_le : hw0 ≠ 0xFFFFFFFF#32 → hw0.toNat ≤ E.effV := fun hne => by
    rcases hhwm0' with hff | ⟨_, _, _, hle, _⟩
    · exact absurd hff hne
    · have heff := kittenSub_mv32_toNat hE; rw [← hmv_ks] at heff; exact heff ▸ hle
  have hpGu_ld := ac_ld_hdr64 (off := 432#64) (i := 50) (by rw [BitVec.add_assoc]; rfl)
    (by rw [hpre.hdr_len]; decide) hm_top
  have hgu33_ld : loadVal m i32 (pGu + BitVec.ofNat 64 (i32.bytes * 33)) = some (gu[33]'hgu33_lt) :=
    ac_ld_r hm_top fun h => loadVal_array (by decide) hgu33_lt h
  have hgu5_ld : loadVal m i32 (pGu + BitVec.ofNat 64 (i32.bytes * 5)) = some (gu[5]'hgu5_lt) :=
    ac_ld_r hm_top fun h => loadVal_array (by decide) hgu5_lt h
  dsimp only [k2AddGuScanSub]
  refine ac_wp_ld64_off hpGu_ld ?_
  rw [hpGu_eq]
  refine ac_wp_ld32_s hgu33_ld (by decide) <| ac_wp_ld32_s hgu5_ld (by decide) ?_
  rw [show gu[33] = hw0 from hhw0_def.symm, show gu[5] = miv0 from hmiv0_def.symm]
  refine wp_while_state (ts := [i32, i32, i32]) (α := Nat × BitVec 32 × BitVec 32)
    (fun p => (p.2.1, p.2.2, BitVec.ofNat 32 p.1, ())) (fun p => sz.toNat - p.1)
    (fun p m' => p.1 ≤ sz.toNat ∧ K2HwmScanRel E.effV xs hw0 p.1 p.2.1 ∧ m' = m) ?_ ?_
  · intro _Jlp hJlp
    exact head_wp_jump rfl rfl (hJlp (0, hw0, miv0) m
      ⟨Nat.zero_le _, k2_hwm_scan_init hhw0_le, rfl⟩)
  · rintro _Jlp ⟨xi, hw, miv⟩ m_lp ⟨hxi, hrel, hm_lp⟩ ih
    rw [Blocks.get_here]; dsimp only
    subst m_lp
    refine ac_jnz_ult (fun hlt => ?_) (fun hnot => ?_)
    · obtain ⟨hxi_lt, hxi_xs, hof, hadd_bv, hxv_b⟩ :=
        k2_hwm_scan_bounds hE hxi hpre.sz_lt hpre.sz_le hnv_le hxlits hlt
      obtain ⟨hxv_eq, hxv_le⟩ := hxv_b hxi_xs
      have hxs_ld : loadVal m i32 (lits_ptr + BitVec.ofNat 64 (i32.bytes * xi)) =
          some (xs[xi]'hxi_xs) :=
        ac_ld_r hm_top fun h => ac_ld_r h fun h => loadVal_array (by decide) hxi_xs h
      refine ac_wp_ld32 hxs_ld hof <|
        head_wp_lshr_imm (c := 1) rfl rfl <| head_wp_add rfl rfl <|
        wp_join_state1 (α := BitVec 32) id (fun _ m1 => m1 = m) ?_ ?_
      · rintro _Jm miv1 m1 hm1
        rw [Blocks.get_here]; subst m1
        refine wp_unroll_group fun Jhw hJhw => ?_
        have hgo : ∀ hw', K2HwmScanRel E.effV xs hw0 (xi + 1) hw' → Jhw (hw', ()) m :=
          fun hw' hrel' => hJhw (hw', ()) m <| by
            rw [Blocks.get_here]
            refine head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
            dsimp only [LeanQbe.T.vals, Arg.val, Prod.fst]
            rw [hadd_bv]
            exact ih (xi + 1, hw', miv1) m (ac_sub_lt hxi_lt) ⟨hxi_lt, hrel', rfl⟩
        exact ac_jnz_ne_i
          (fun hne => ac_jnz_ugt
            (fun hgt => head_wp_jump rfl rfl <|
              hgo _ (k2_hwm_scan_step_lt hrel hne hgt hxv_eq hxv_le))
            (fun hle => head_wp_jump rfl rfl <| hgo hw (k2_hwm_scan_step_ge hrel hle hxv_eq)))
          (fun hff => head_wp_jump rfl rfl <| hgo hw (k2_hwm_scan_step_ff hE hrel hff))
      · intro _Jm hJm
        exact ac_jnz_ugt
          (fun _ => head_wp_jump rfl rfl <| hJm _ m rfl)
          (fun _ => head_wp_jump rfl rfl <| hJm miv m rfl)
    · have hxi_b : xi < 2 ^ 32 := Nat.lt_trans (Nat.lt_of_le_of_lt hxi hpre.sz_lt) (by decide)
      have hof : (BitVec.ofNat 32 xi).toNat = xi := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxi_b]
      have hxi_eq : xi = sz.toNat := Nat.le_antisymm hxi (hof ▸ hnot)
      subst hxi_eq
      have hst5 := ac_st_r hm_top fun h => store_array (t := i32) miv (by decide) hgu5_lt h
      refine ac_wp_st32_s hst5 (by decide) rfl fun mGu5 hmGu5 =>
        wp_join0 (K2GuUpdPost hp pGu lits_ptr pScr hdrTail gu xs scr hw R) ?_ ?_
      · rintro _Jgu m1 hupd
        clear hmGu5 hm_top
        rw [Blocks.get_here]
        exact hcont hw m1 (by rw [← hL_def, ← hks_def, ← hE_def]; exact hrel) hupd
      · intro _Jgu hJgu
        have hgu33_lt' : 33 < (gu.set 5 miv).length := by rw [List.length_set]; exact hgu33_lt
        have hst33 := ac_st_r hmGu5 fun h => store_array (t := i32) hw (by decide) hgu33_lt' h
        exact ac_jnz_ne_i
          (fun _ => ac_wp_st32_s hst33 (by decide) rfl fun mGu33 hmGu33 =>
            head_wp_jump rfl rfl <| hJgu mGu33 (k2_gu_upd_ne hpre.gu_len hmGu33))
          (fun hff => head_wp_jump rfl rfl <| hJgu mGu5
            (k2_gu_upd_ff hE hpre.gu_len hgu33_lt hhw0_def hrel hff hmGu5))

/-! ## 4. Main `Func.wp` Theorems for `kitten_add_clause` -/

/-- Full-strength `FullMem`-free WP proof for `kitten_add_clause`. -/
public theorem kitten_add_clause_full_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec) :
    ∀ (hp lits_ptr : BitVec 64) (sz : BitVec 32) (P : (Nat → Bool) → Prop)
      (cap pScr pGu : BitVec 64) (hdrTail : List (BitVec 64))
      (gu scr xs : List (BitVec 32)) (R : Mem 64 → Prop)
      (m : Mem 64) (Q : Post [.bool]) (X : XPost),
      KittenAddClauseFullPre P cap pScr pGu hdrTail gu scr xs sz →
      (array (t := i64) (hp + 32#64) hdrTail ⋆ array (t := i32) pScr scr ⋆
        array (t := i32) pGu gu ⋆ array (t := i32) lits_ptr xs ⋆ R) m →
      (∀ (ok : Bool) (gu' scr' : List (BitVec 32)) (m' : Mem 64),
        KittenAddClauseFullPost P cap gu scr xs gu' scr' sz ok →
        (array (t := i64) (hp + 32#64) hdrTail ⋆ array (t := i32) pScr scr' ⋆
          array (t := i32) pGu gu' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' →
        Q (ok, ()) m') →
      Func.wp Γ kitten_add_clause_body (hp, lits_ptr, sz, ()) m Q X := by
  intro hp lits_ptr sz P cap pScr pGu hdrTail gu scr xs R m Q X hpre hm hQ
  dsimp only [Func.wp]
  rw [k2AddGuScanSub_eq]
  refine k2_add_gu_scan_wp hpre rfl hm
    fun hw m1 hrel ⟨gu', hgu'_len, hgu_other, hgu'_33, hm1⟩ => ?_
  refine wp_congr_expr (by dsimp only [k2AddPostGuSub]) ?_
  exact k2_add_post_gu hMaxV hAddTicks hWatch hpre rfl hrel hgu'_len hgu_other hgu'_33 hm1 hQ

/-- Public `Spec.Kitten.kittenAddClauseSpec` WP proof for `kitten_add_clause`. -/
public theorem kitten_add_clause_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec) :
    ∀ args m Q X, kittenAddClauseSpec args m Q X →
      Func.wp Γ kitten_add_clause_body args m Q X := by
  rintro ⟨hp, lits_ptr, sz, ⟨⟩⟩ m Q X
    ⟨h, avail, maxV, nv, P, gu, scr, xs, R, hlive, hsz_le, hsz_lt, hxs_lt, hent, hm, hQ⟩
  have hpre : KittenAddClauseFullPre P h.scratch_cap h.scratch_buf h.glue_used
      (fullHdrTailWords h) gu scr xs sz :=
    ⟨fullHdrTailWords_length h, fullHdrTailWords_glue_used h,
      fullHdrTailWords_scratch_buf h, fullHdrTailWords_scratch_cap h,
      hlive.hdrOk.scr_ge, hlive.hdrOk.scratch_cap_lt, hlive.gu_len, hlive.scr_len,
      hlive.inv, hlive.trailSynced, hlive.lvl_zero, hsz_le, hsz_lt,
      by rw [hlive.nv_eq]; intro i hi
         have hlt := hxs_lt i hi
         have hnv_b : nv < 2 ^ 32 :=
           Nat.lt_of_le_of_lt (Nat.le_trans hlive.nv_le
             (hlive.hdrOk.maxV_eq ▸ (kittenMaxVars_bounds hlive.hdrOk.scr_ge).2.1)) (by decide)
         rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv_b],
      hent, hlive.hwmClean⟩
  have hm' : (array (t := i64) (hp + 32#64) (fullHdrTailWords h) ⋆
      array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.glue_used gu ⋆
      array (t := i32) lits_ptr xs ⋆ (bytes hp (KissatDimacs.toBytes h.d) ⋆ R)) m := by
    rw [fullHdr_eq_d_tail h hp] at hm
    exact ac_perm_wrap_in hm
  refine kitten_add_clause_full_wp Γ hMaxV hAddTicks hWatch
    hp lits_ptr sz P h.scratch_cap h.scratch_buf h.glue_used (fullHdrTailWords h)
    gu scr xs (bytes hp (KissatDimacs.toBytes h.d) ⋆ R) m Q X hpre hm'
    fun ok gu' scr' m' hpost hm_out => ?_
  have hlive' : KittenLive P h hp avail maxV nv gu' scr' :=
    ⟨hlive.hdrOk, hlive.nv_le, hpost.gu_len, hpost.scr_len, hpost.inv, hpost.sync,
      hpost.lvl_zero, hpost.nv_eq.trans hlive.nv_eq,
      hpost.nassump_eq.trans hlive.nassump_zero, hpost.hwmClean⟩
  have hm_back : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
      array (t := i32) h.scratch_buf scr' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' := by
    rw [fullHdr_eq_d_tail h hp]
    exact ac_perm_wrap_out hm_out
  exact hQ ok gu' scr' m' hlive' hpost.false_eq hm_back

/-- Public `Spec.Kitten.kittenAddClauseFullSpec` WP proof for `kitten_add_clause`. -/
public theorem kitten_add_clause_full_wp_spec (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec) :
    ∀ args m Q X, kittenAddClauseFullSpec args m Q X →
      Func.wp Γ kitten_add_clause_body args m Q X := by
  rintro ⟨hp, lits_ptr, sz, ⟨⟩⟩ m Q X
    ⟨h, P, gu, scr, xs, R, hge, hlt, hgu, hscr, hinv, hsync, hlvl, hsz_le, hsz_lt, hxs_lt,
      hent, hhwm, hm, hQ⟩
  have hpre : KittenAddClauseFullPre P h.scratch_cap h.scratch_buf h.glue_used
      (fullHdrTailWords h) gu scr xs sz :=
    ⟨fullHdrTailWords_length h, fullHdrTailWords_glue_used h,
      fullHdrTailWords_scratch_buf h, fullHdrTailWords_scratch_cap h,
      hge, hlt, hgu, hscr, hinv, hsync, hlvl, hsz_le, hsz_lt, hxs_lt, hent, hhwm⟩
  have hm' : (array (t := i64) (hp + 32#64) (fullHdrTailWords h) ⋆
      array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.glue_used gu ⋆
      array (t := i32) lits_ptr xs ⋆ (bytes hp (KissatDimacs.toBytes h.d) ⋆ R)) m := by
    rw [fullHdr_eq_d_tail h hp] at hm
    exact ac_perm_wrap_in hm
  refine kitten_add_clause_full_wp Γ hMaxV hAddTicks hWatch
    hp lits_ptr sz P h.scratch_cap h.scratch_buf h.glue_used (fullHdrTailWords h)
    gu scr xs (bytes hp (KissatDimacs.toBytes h.d) ⋆ R) m Q X hpre hm'
    fun ok gu' scr' m' hpost hm_out => ?_
  have hm_back : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
      array (t := i32) h.scratch_buf scr' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' := by
    rw [fullHdr_eq_d_tail h hp]
    exact ac_perm_wrap_out hm_out
  exact hQ ok gu' scr' m' hpost hm_back

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
