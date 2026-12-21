/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Analyze
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Proof of `kitten_analyze` (`Proofs.Kitten.kitten_analyze`)

Proves `Func.wp Γ kitten_analyze_body` against `kittenAnalyzeSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC.Ext FC.Head
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Pure `Nat`/`BitVec`, Separation & `FC.Head` Micro-Kit -/

private theorem ka_z64_eq (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    have hx : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

private theorem ka_addr4 (b : BitVec 64) {x : BitVec 32} {i : Nat} (hi : x.toNat = i) :
    b + x.setWidth 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * i) := by
  subst hi; congr 1; rw [← ka_z64_eq]
  change BitVec.ofNat 64 x.toNat * 4#64 = BitVec.ofNat 64 (4 * x.toNat)
  rw [BitVec.ofNat_mul, BitVec.mul_comm]

private theorem ka_addr4_s (b : BitVec 64) {x : BitVec 32} {i : Nat}
    (hi : x.signExtend 64 = BitVec.ofNat 64 i) :
    b + x.signExtend 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * i) := by
  congr 1; rw [hi]; change BitVec.ofNat 64 i * 4#64 = BitVec.ofNat 64 (4 * i)
  rw [BitVec.ofNat_mul, BitVec.mul_comm]

private theorem ka_add1 {x : BitVec 32} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx hn)]

private theorem ka_sub1 {x : BitVec 32} (hx : 0 < x.toNat) : (x - 1#32).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr hx)

private theorem ka_sub_lt {i n : Nat} (hi : i < n) : n - (i + 1) < n - i :=
  Nat.sub_lt_sub_left hi (Nat.lt_succ_self _)

private theorem ka_div2_lt {l n m : Nat} (hl : l < 2 * n) (hnm : n ≤ m) : l / 2 < m :=
  Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hl) hnm

private theorem ka_shl1 {x : BitVec 32} (hx : x.toNat < 32768) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hx (by decide)) (by decide))]

private theorem ka_shl1_or1 {x : BitVec 32} (hx : x.toNat < 32768) :
    ((x <<< 1#32) ||| 1#32).toNat = 2 * x.toNat + 1 := by
  have hsh : (x <<< (1 : Nat)).toNat = x.toNat <<< 1 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hx (by decide)) (by decide))]
  rw [BitVec.toNat_or, show (x <<< 1#32).toNat = (x <<< (1 : Nat)).toNat from rfl, hsh,
    show (1#32 : BitVec 32).toNat = 1 from rfl,
    ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2 ^ 1),
    Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]

private theorem ka_hdr_lt25 (ks : KittenState) {i : Nat} (hi : i < 25) :
    i < (kittenHdrWords ks).length :=
  Nat.lt_of_lt_of_le hi (by rw [kittenHdrWords, List.length_append]; exact Nat.le_add_right 25 _)

private def K2AnaBox (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  K2AnalyzeMem E kPtr ks R m

private theorem ka_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)

private theorem ka_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  ka_ld_l (sep_comm P Q ▸ h) hl

private theorem ka_ld_r4 {A B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m)
    (hl : ∀ {m1}, E m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  ka_ld_r h fun h => ka_ld_r h fun h => ka_ld_r h fun h => ka_ld_r h hl

private theorem ka_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let ⟨hok, hp'⟩ := hs hp
  ⟨storeOk_frame hm hok, sep_eq_subst hp' (storeMem_frame hm hok v)⟩

private theorem ka_st_r {P Q Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  let ⟨hok, h'⟩ := ka_st_l (sep_comm P Q ▸ h) hs; ⟨hok, sep_comm Q' P ▸ h'⟩

private theorem ka_st_r4 {A B C D E E' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m)
    (hs : ∀ {m1}, E m1 → storeOk m1 t a ∧ E' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ (B ⋆ (C ⋆ (D ⋆ E')))) (storeMem m t a v) :=
  ka_st_r h fun h => ka_st_r h fun h => ka_st_r h fun h => ka_st_r h hs

private theorem ka_st_arr {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    {i : Nat} {m : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ h); ⟨h1, sep_comm _ P ▸ h2⟩

private theorem ka_ld_hdr {E kPtr ks R m} {i : Nat}
    (hi : i < (kittenHdrWords ks).length) (hm : K2AnaBox E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * i)) = some ((kittenHdrWords ks)[i]'hi) :=
  loadVal_array (by decide) hi hm

private theorem ka_st_hdr {E kPtr ks R m} {i : Nat} (v : BitVec 32)
    (hi : i < (kittenHdrWords ks).length) (hm : K2AnaBox E kPtr ks R m)
    (ks' : KittenState) (h0 : (kittenHdrWords ks).set i v = kittenHdrWords ks')
    (h1 : K2AnalyzeMem E kPtr ks' R =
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
                          (kittenAnalyzeRest E kPtr ks ⋆ R)))))))))))) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K2AnaBox E kPtr ks' R (storeMem m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  let ⟨hs1, hs2⟩ := store_array (t := i32) v (by decide) hi hm
  ⟨hs1, by change K2AnalyzeMem _ _ _ _ _; rw [h1, ← h0]; exact hs2⟩

private theorem ka_ld_lvl {E kPtr ks R m} {i : Nat}
    (hi : i < ks.lvlArr.length) (hm : K2AnaBox E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oLvl) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.lvlArr[i]'hi) :=
  ka_ld_r hm fun h => loadVal_array (by decide) hi h

private theorem ka_ld_rsn {E kPtr ks R m} {i : Nat}
    (hi : i < ks.rsn.length) (hm : K2AnaBox E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oRsn) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.rsn[i]'hi) :=
  ka_ld_r hm fun h => ka_ld_r h fun h => loadVal_array (by decide) hi h

private theorem ka_ld_trl {E kPtr ks R m} {i : Nat}
    (hi : i < ks.trl.length) (hm : K2AnaBox E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oTrl) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.trl[i]'hi) :=
  ka_ld_r hm fun h => ka_ld_r h fun h => ka_ld_r h fun h => loadVal_array (by decide) hi h

private theorem ka_ld_flags {E kPtr ks R m} {i : Nat}
    (hi : i < ks.flags.length) (hm : K2AnaBox E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oFlags) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.flags[i]'hi) :=
  ka_ld_r4 hm fun h => loadVal_array (by decide) hi h

private theorem ka_st_flags {E kPtr ks R m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.flags.length) (hm : K2AnaBox E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oFlags) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K2AnaBox E kPtr { ks with flags := ks.flags.set i v } R
      (storeMem m i32
        (kPtr + BitVec.ofNat 64 (4 * E.oFlags) + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  ka_st_r4 hm fun h => store_array (t := i32) v (by decide) hi h

private theorem ka_ld_ana {E kPtr ks R m} {i : Nat}
    (hi : i < ks.ana.length) (hm : K2AnaBox E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oAna) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.ana[i]'hi) :=
  ka_ld_r4 hm fun h => ka_ld_r h fun h => loadVal_array (by decide) hi h

private theorem ka_ld_kl {E kPtr ks R m} {i : Nat}
    (hi : i < ks.kl.length) (hm : K2AnaBox E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oKl) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.kl[i]'hi) :=
  ka_ld_r4 hm fun h => ka_ld_r h fun h => ka_ld_r h fun h => loadVal_array (by decide) hi h

private theorem ka_st_kl {E kPtr ks R m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.kl.length) (hm : K2AnaBox E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oKl) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K2AnaBox E kPtr { ks with kl := ks.kl.set i v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oKl) + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  ka_st_r4 hm fun h => ka_st_r h fun h => ka_st_r h fun h =>
    store_array (t := i32) v (by decide) hi h

private theorem ka_st_clOff {E kPtr ks R m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.clOff.length) (hm : K2AnaBox E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClOff) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K2AnaBox E kPtr { ks with clOff := ks.clOff.set i v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClOff) + BitVec.ofNat 64 (i32.bytes * i))
        v) :=
  ka_st_r4 hm fun h => ka_st_r h fun h => ka_st_r h fun h => ka_st_r h fun h =>
    store_array (t := i32) v (by decide) hi h

private theorem ka_st_clSz {E kPtr ks R m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.clSz.length) (hm : K2AnaBox E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClSz) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K2AnaBox E kPtr { ks with clSz := ks.clSz.set i v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClSz) + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  ka_st_r4 hm fun h => ka_st_r4 h fun h => store_array (t := i32) v (by decide) hi h

private theorem ka_st_arena {E kPtr ks R m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.arena.length) (hm : K2AnaBox E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K2AnaBox E kPtr { ks with arena := ks.arena.set i v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.ofNat 64 (i32.bytes * i))
        v) :=
  ka_st_r4 hm fun h => ka_st_r4 h fun h => ka_st_r h fun h =>
    store_array (t := i32) v (by decide) hi h

private theorem ka_st_units {E kPtr ks R m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.units.length) (hm : K2AnaBox E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oUnits) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K2AnaBox E kPtr { ks with units := ks.units.set i v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oUnits) + BitVec.ofNat 64 (i32.bytes * i))
        v) :=
  ka_st_r4 hm fun h => ka_st_r4 h fun h => ka_st_r h fun h => ka_st_r h fun h =>
    ka_st_l h fun h => ka_st_arr (t := i32) v (by decide) hi h

section HeadComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem ka_wp_ptr32 {base : BitVec 64} {idx : Arg Val i32} {i : Nat}
    {k : K1 rs i64} (hi : idx.val.toNat = i)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (i32.bytes * i), ())) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ k) m :=
  head_wp_zext (va := idx.val) rfl (by decide) <|
    head_wp_mul (va := idx.val.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.val.setWidth 64 * 4#64) rfl rfl <| by
      rw [ka_addr4 base hi]; exact hk

private theorem ka_wp_ld32 {base : BitVec 64} {idx : Arg Val i32} {i : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hi : idx.val.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 => .load i32 (.var p3.1) k) m :=
  head_wp_zext (va := idx.val) rfl (by decide) <|
    head_wp_mul (va := idx.val.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.val.setWidth 64 * 4#64) rfl rfl <|
    head_wp_load (ka_addr4 base hi) hl hk

private theorem ka_wp_ld32_s {base : BitVec 64} {idx : BitVec 32} {i : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hi : idx.signExtend 64 = BitVec.ofNat 64 i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.sext 32 64, (.imm idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 => .load i32 (.var p3.1) k) m :=
  head_wp_sext (va := idx) rfl (by decide) <|
    head_wp_mul (va := idx.signExtend 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.signExtend 64 * 4#64) rfl rfl <|
    head_wp_load (ka_addr4_s base hi) hl hk

private theorem ka_wp_st32 {base : BitVec 64} {idx val : Arg Val i32} {i : Nat} {vv : BitVec 32}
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
    ⟨ka_addr4 base hi ▸ hs.1, hk _ (hv ▸ ka_addr4 base hi ▸ hs.2)⟩

private theorem ka_wp_st32_s {base : BitVec 64} {idx : BitVec 32} {val : Arg Val i32}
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
    ⟨ka_addr4_s base hi ▸ hs.1, hk _ (hv ▸ ka_addr4_s base hi ▸ hs.2)⟩

private theorem ka_wp_st {addr : BitVec 64} {val : Arg Val i32} {vv : BitVec 32}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i32 addr ∧ P (storeMem m i32 addr vv))
    (hv : val.val = vv) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) val (.var addr) k) m :=
  ⟨hs.1, hk _ (hv ▸ hs.2)⟩

private theorem ka_jnz_ult {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ka_jnz_ugt {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ka_jnz_ugt_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ka_jnz_uge {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))

private theorem ka_jnz_eq {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem ka_jnz_eq_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem ka_jnz_ne_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))

end HeadComb

/-! ## 2. Subexpression Slices & Phase 1 UIP Loop Step -/

private c0_subexpr_slice! k2aPrologueSub from kitten_analyze_body at []
  cut [cont at [to_call]]
private c0_subexpr_slice! k2aMainOuterSub from kitten_analyze_body at [to_call, callSkip]
  cut [contJlvl at [to_group, body 0, to_group, body 0, to_jnz 2, jnzF]]
private c0_subexpr! k2aUipStepSub from kitten_analyze_body at [to_group, entry, body 0]
private c0_subexpr! k2aJlvlRoot from kitten_analyze_body at
  [to_group, body 0, to_group, body 0, to_jnz 2, jnzF]
private c0_subexpr_slice! k2aJlvlSwapSub from k2aJlvlRoot at []
  cut [cont at [to_group, body 0, to_jnz, jnzF]]
private c0_subexpr! k2aPostSwapSub from k2aJlvlRoot at [to_group, body 0, to_jnz, jnzF]
private c0_subexpr! k2aPostMtfLearnSub from k2aPostSwapSub at [body 0, to_jnz, jnzF]
private c0_subexpr_slice! k2aLearnGuardSub from k2aPostMtfLearnSub at []
  cut [cont at [to_jnz 2, jnzF, to_group]]
private c0_subexpr! k2aLearnTailSub from k2aPostMtfLearnSub at
  [to_jnz 2, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0]
private c0_subexpr_slice! k2aLearnStoreSub from k2aLearnTailSub at []
  cut [cont at [to_call]]
private c0_subexpr! k2aUnitOrWatchSub from k2aLearnTailSub at
  [letSkip 6, storeSkip, letSkip 4, storeSkip, callSkip 2]

private noncomputable def k2aUipStepExpr (E : KittenSub) (kPtr : BitVec 64)
    (clvl idx_bv : BitVec 32) (B : Cont [i32, i32]) (L' : Cont [i32]) :
    Expr Val Cont [.bool] :=
  k2aUipStepSub kPtr (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
    (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) clvl
    (B, ()) (L', ()) idx_bv

private theorem k2a_uip_loop_step {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks st : KittenState} {clvl idx_bv : BitVec 32} {R : Mem 64 → Prop} {mL : Mem 64}
    {B : Cont [i32, i32]} {L' : Cont [i32]}
    (hAnaCl : Γ.Has "kitten_analyze_clause" kittenAnalyzeClauseSpec)
    (hE : E.Valid) (hclvl : clvl = ks.lvl)
    (hinvL : KittenAnaInv E P st idx_bv.toNat) (hpresL : KittenAnaPreserved ks st)
    (htlL : kittenTailEq E.cap ks st)
    (hentL : kittenSemEntails P (kittenResolventLits st idx_bv.toNat))
    (hmL : K2AnaBox E kPtr st R mL)
    (hB : ∀ (b : BitVec 32 × BitVec 32 × KittenState) (mb : Mem 64),
      K2AnaBrkPost E P ks b.2.1 b.2.2 ∧ K2AnaBox E kPtr b.2.2 R mb →
      B (b.1, b.2.1, ()) mb)
    (hL : ∀ (p : BitVec 32 × KittenState) (ml : Mem 64), p.1.toNat < idx_bv.toNat →
      KittenAnaInv E P p.2 p.1.toNat ∧ KittenAnaPreserved ks p.2 ∧
      kittenTailEq E.cap ks p.2 ∧ kittenSemEntails P (kittenResolventLits p.2 p.1.toNat) ∧
      K2AnaBox E kPtr p.2 R ml → L' (p.1, ()) ml) :
    wp Γ Q X (k2aUipStepExpr E kPtr clvl idx_bv B L') mL := by
  dsimp only [k2aUipStepExpr, k2aUipStepSub]
  refine ka_wp_ld32 (ka_ld_hdr (i := 20) (ka_hdr_lt25 st (by decide)) hmL) rfl <|
    ka_jnz_ugt_i (fun _ => ?_) (fun _ => head_wp_jump rfl rfl <|
      hB (idx_bv, 0xFFFFFFFF#32, st) mL ⟨k2AnaBrkPost_of_uip_ff hinvL hpresL htlL, hmL⟩)
  refine ka_jnz_eq_i
    (fun _ => head_wp_jump rfl rfl <|
      hB (idx_bv, 0xFFFFFFFF#32, st) mL ⟨k2AnaBrkPost_of_uip_ff hinvL hpresL htlL, hmL⟩)
    (fun hne => ?_)
  have hidx_pos : 0 < idx_bv.toNat := Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
  have hidx_sub : (idx_bv - 1#32).toNat = idx_bv.toNat - 1 := ka_sub1 hidx_pos
  have hidx_dec : (idx_bv - 1#32).toNat < idx_bv.toNat :=
    hidx_sub ▸ Nat.sub_lt hidx_pos (by decide)
  let p := st.trl[idx_bv.toNat - 1]?.getD 0#32
  obtain ⟨hidx'_lt, hidx'_mv, hp_lt, hpv_eq, hpv_mv, hidx_succ, hp_eq, _⟩ :=
    k2a_ana_loop_p_facts hinvL hidx_pos hidx_sub
  have hinvL' : KittenAnaInv E P st ((idx_bv.toNat - 1) + 1) := by rwa [← hidx_succ]
  have hentL' : kittenSemEntails P (kittenResolventLits st ((idx_bv.toNat - 1) + 1)) := by
    rwa [← hidx_succ]
  have hidx_trl : idx_bv.toNat - 1 < st.trl.length := hinvL.shapes.trl_len ▸ hidx_sub ▸ hidx'_mv
  have hp_get : st.trl[idx_bv.toNat - 1]'hidx_trl = p := by
    dsimp only [p]; rw [List.getElem?_eq_getElem hidx_trl, Option.getD_some]
  have hpv_fl : p.toNat / 2 < st.flags.length := hinvL.shapes.flags_len ▸ hpv_eq ▸ hpv_mv
  have hpv_lv : p.toNat / 2 < st.lvlArr.length := hinvL.shapes.lvlArr_len ▸ hpv_eq ▸ hpv_mv
  have hpv_rs : p.toNat / 2 < st.rsn.length := hinvL.shapes.rsn_len ▸ hpv_eq ▸ hpv_mv
  refine head_wp_sub rfl rfl <|
    ka_wp_ld32 (ka_ld_trl hidx_trl hmL) hidx_sub <|
    head_wp_lshr_imm rfl rfl <|
    wp_unroll_group fun Js hJs => ?_
  rw [hp_get]
  refine ka_wp_ld32 (ka_ld_flags hpv_fl hmL) hpv_eq <|
    head_wp_and rfl rfl <|
    ka_jnz_ne_i (fun hfl_t => ?_) (fun hfl_f => ?_)
  · have hfl_hit : (st.flags[p.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
      rwa [List.getElem?_eq_getElem hpv_fl, Option.getD_some]
    refine ka_wp_ld32 (ka_ld_lvl hpv_lv hmL) hpv_eq <|
      ka_jnz_eq (fun hlv_t => ?_) (fun hlv_f => ?_)
    · have hlvl_hit : st.lvlArr[p.toNat / 2]?.getD 0#32 = st.lvl := by
        rw [List.getElem?_eq_getElem hpv_lv, Option.getD_some, hpresL.lvl, ← hclvl]; exact hlv_t
      obtain ⟨_, hinv1, hpres1, htl1', hres_hit⟩ :=
        k2a_resolvent_step_hit hinvL' ⟨hfl_hit, hlvl_hit⟩
      have hent_hit : kittenSemEntails P ((p.toNat ^^^ 1) ::
          kittenResolventLits { st with openCnt := st.openCnt - 1#32 } (idx_bv.toNat - 1)) :=
        kittenSemEntails_subset hres_hit hentL'
      let st1 : KittenState := { st with openCnt := st.openCnt - 1#32 }
      refine ka_wp_ptr32 (i := 20) rfl <|
        ka_wp_ld32 (ka_ld_hdr (i := 20) (ka_hdr_lt25 st (by decide)) hmL) rfl <|
        head_wp_sub rfl rfl <|
        ka_wp_st (ka_st_hdr (i := 20) (st.openCnt - 1#32) (ka_hdr_lt25 st (by decide)) hmL
          st1 rfl rfl) rfl fun m1 hm1 =>
        ka_wp_ld32 (ka_ld_hdr (i := 20) (ka_hdr_lt25 st1 (by decide)) hm1) rfl <|
        ka_jnz_eq_i
          (fun hop0 => head_wp_xor rfl rfl <| head_wp_jump rfl rfl <|
            hB (idx_bv - 1#32, p ^^^ 1#32, st1) m1
              ⟨k2a_ana_uip_exit_post hinv1 hpresL hpres1 htlL htl1' rfl
                hop0 hp_lt hlvl_hit hent_hit, hm1⟩)
          (fun hst1_ne => ?_)
      have hst1_pos : 0 < st1.openCnt.toNat :=
        Nat.pos_of_ne_zero fun h => hst1_ne (BitVec.eq_of_toNat_eq h)
      obtain ⟨_, _, _, hrsn_ne, hrsn_lt, hp_mem, hp_uniq, hoth⟩ :=
        k2a_rsn_pre hinv1 hidx'_lt hst1_pos hlvl_hit
      refine ka_wp_ld32 (ka_ld_rsn (ks := st1) hpv_rs hm1) hpv_eq <|
        ka_jnz_eq_i
          (fun hrsn_ff => False.elim <| hrsn_ne <| by
            dsimp only; rw [hpv_eq, List.getElem?_eq_getElem hpv_rs, Option.getD_some]
            exact hrsn_ff)
          (fun _ => ?_)
      have hm1' : (kittenMem E kPtr st1 ⋆ R) m1 := k2Analyze_to_kittenMem hm1
      have hrsn_get : st.rsn[p.toNat / 2]'hpv_rs = st.rsn[(p >>> 1).toNat]?.getD 0#32 := by
        rw [hpv_eq, List.getElem?_eq_getElem hpv_rs, Option.getD_some]
      rw [hrsn_get]
      refine wp_call_of_spec _ _
        (hAnaCl (kPtr, st.rsn[(p >>> 1).toNat]?.getD 0#32, p >>> 1, ()) _ _ _
          ⟨E, P, st1, idx_bv.toNat - 1, R,
            ⟨hE, hinv1, hrsn_lt, ⟨p.toNat / 2, Nat.div_lt_of_lt_mul hp_lt, hlvl_hit⟩,
              fun l hl hne =>
                let h1 := hoth l hl (hpv_eq ▸ hne); ⟨h1.1, fun _ => h1.2⟩,
              fun _ => ⟨p.toNat, hp_mem, hpv_eq.symm, hp_uniq, hfl_hit, hlvl_hit, hent_hit⟩⟩,
            hm1', ?_⟩)
      rintro ks2 m2 ⟨hinv2, hpres2, htl2, hent2, _⟩ hm2
      exact head_wp_jump rfl rfl <| hJs (0xFFFFFFFF#32, ()) m2 <| by
        rw [Blocks.get_here]
        exact head_wp_jump rfl rfl <| hL (idx_bv - 1#32, ks2) m2 hidx_dec
          ⟨by dsimp only; rw [hidx_sub]; exact hinv2,
           kittenAnaPreserved_trans hpresL (kittenAnaPreserved_trans hpres1 hpres2),
           kittenTailEq_trans (kittenTailEq_trans htlL htl1') htl2,
           by dsimp only; rw [hidx_sub]; exact hent2, kittenMem_to_k2Analyze hm2⟩
    · have hnlv : st.lvlArr[p.toNat / 2]?.getD 0#32 ≠ st.lvl := by
        rw [List.getElem?_eq_getElem hpv_lv, Option.getD_some, hpresL.lvl, ← hclvl]; exact hlv_f
      obtain ⟨hinvS, hresS⟩ := k2a_resolvent_step_skip hinvL' fun h => hnlv h.2
      exact head_wp_jump rfl rfl <| hJs (0xFFFFFFFF#32, ()) mL <| by
        rw [Blocks.get_here]
        exact head_wp_jump rfl rfl <| hL (idx_bv - 1#32, st) mL hidx_dec
          ⟨by dsimp only; rw [hidx_sub]; exact hinvS, hpresL, htlL,
           by dsimp only; rw [hidx_sub, ← hresS]; exact hentL', hmL⟩
  · have hfl0 : (st.flags[p.toNat / 2]?.getD 0#32 &&& 2#32) = 0#32 := by
      rwa [List.getElem?_eq_getElem hpv_fl, Option.getD_some]
    obtain ⟨hinvS, hresS⟩ := k2a_resolvent_step_skip hinvL' fun h => h.1 hfl0
    exact head_wp_jump rfl rfl <| hJs (0xFFFFFFFF#32, ()) mL <| by
      rw [Blocks.get_here]
      exact head_wp_jump rfl rfl <| hL (idx_bv - 1#32, st) mL hidx_dec
        ⟨by dsimp only; rw [hidx_sub]; exact hinvS, hpresL, htlL,
         by dsimp only; rw [hidx_sub, ← hresS]; exact hentL', hmL⟩

/-! ## 3. Phase 2: `kl[0] = uip`, Jump-Level Loop, & Watch-Lit Swap -/

private noncomputable def k2aJlvlSwapExpr (E : KittenSub) (kPtr : BitVec 64) (uip : BitVec 32)
    (cont : BitVec 32 → BitVec 32 → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  k2aJlvlSwapSub kPtr (kPtr + BitVec.ofNat 64 (4 * E.oLvl))
    (kPtr + BitVec.ofNat 64 (4 * E.oKl)) uip cont

private theorem k2a_jlvl_swap_perm {kl0 klc : List (BitVec 32)} {lvlArr : List (BitVec 32)}
    {uip jlvl il : BitVec 32} {nkl idx k' : Nat} {effV : Nat}
    {hi_kl : idx < klc.length} {h1_kl : 1 < klc.length}
    {hlv_lt : (klc[idx]'hi_kl).toNat / 2 < lvlArr.length}
    (hklc_len : klc.length = effV) (hklc0 : klc[0]? = some uip)
    (hi_gt : 1 < idx) (hi_lt : idx < nkl)
    (hk'1 : 1 ≤ k') (hk'lt : k' < nkl) (hk'eq : klc[idx]? = kl0[k']?)
    (hil_def : il = lvlArr[(klc[idx]'hi_kl).toNat / 2]'hlv_lt)
    (hgt : jlvl.toNat < il.toNat)
    (hfwd : ∀ k, 1 ≤ k → k < nkl → ∃ k1, 1 ≤ k1 ∧ k1 < nkl ∧ klc[k]? = kl0[k1]?)
    (hbwd : ∀ k, 1 ≤ k → k < nkl → ∃ k1, 1 ≤ k1 ∧ k1 < nkl ∧ kl0[k]? = klc[k1]?)
    (hall_le : ∀ k, 1 ≤ k → k < idx →
      (lvlArr[(klc[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat) :
    let klc' := (klc.set idx (klc[1]'h1_kl)).set 1 (klc[idx]'hi_kl)
    klc'.length = effV ∧ klc'[0]? = some uip ∧
    (∀ k, 1 ≤ k → k < nkl → ∃ k1, 1 ≤ k1 ∧ k1 < nkl ∧ klc'[k]? = kl0[k1]?) ∧
    (∀ k, 1 ≤ k → k < nkl → ∃ k1, 1 ≤ k1 ∧ k1 < nkl ∧ kl0[k]? = klc'[k1]?) ∧
    (∀ k, 1 ≤ k → k < idx + 1 →
      (lvlArr[(klc'[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ il.toNat) := by
  intro klc'
  have h1_nkl : 1 < nkl := Nat.lt_trans hi_gt hi_lt
  have hidx_ne0 : idx ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (by decide : 0 < 1) hi_gt)
  have h1_ne_idx : 1 ≠ idx := Nat.ne_of_lt hi_gt
  refine ⟨by simp only [klc', List.length_set, hklc_len],
    by simp only [klc', List.getElem?_set_ne (by decide : 1 ≠ 0),
        List.getElem?_set_ne hidx_ne0, hklc0],
    ?_, ?_, ?_⟩
  · intro k hk1 hk_lt
    by_cases hk_1 : k = 1
    · subst hk_1
      refine ⟨k', hk'1, hk'lt, ?_⟩
      rw [List.getElem?_set_self (by rw [List.length_set]; exact h1_kl),
        ← List.getElem?_eq_getElem hi_kl, hk'eq]
    · by_cases hk_i : k = idx
      · subst hk_i
        obtain ⟨k1, hk1_1, hk1_lt, hk1_eq⟩ := hfwd 1 (Nat.le_refl 1) h1_nkl
        refine ⟨k1, hk1_1, hk1_lt, ?_⟩
        rw [List.getElem?_set_ne h1_ne_idx, List.getElem?_set_self hi_kl,
          ← List.getElem?_eq_getElem h1_kl, hk1_eq]
      · obtain ⟨kk, hkk1, hkk_lt, hkk_eq⟩ := hfwd k hk1 hk_lt
        refine ⟨kk, hkk1, hkk_lt, ?_⟩
        rw [List.getElem?_set_ne (Ne.symm hk_1), List.getElem?_set_ne (Ne.symm hk_i), hkk_eq]
  · intro k hk1 hk_lt
    obtain ⟨j, hj1, hj_lt, hjeq⟩ := hbwd k hk1 hk_lt
    by_cases hj_1 : j = 1
    · subst hj_1
      refine ⟨idx, Nat.le_of_lt hi_gt, hi_lt, ?_⟩
      rw [List.getElem?_set_ne h1_ne_idx, List.getElem?_set_self hi_kl,
        ← List.getElem?_eq_getElem h1_kl, ← hjeq]
    · by_cases hj_i : j = idx
      · subst hj_i
        refine ⟨1, Nat.le_refl 1, h1_nkl, ?_⟩
        rw [List.getElem?_set_self (by rw [List.length_set]; exact h1_kl),
          ← List.getElem?_eq_getElem hi_kl, ← hjeq]
      · refine ⟨j, hj1, hj_lt, ?_⟩
        rw [List.getElem?_set_ne (Ne.symm hj_1), List.getElem?_set_ne (Ne.symm hj_i), ← hjeq]
  · intro k hk1 hk_lt
    by_cases hk_1 : k = 1
    · subst hk_1
      rw [List.getElem?_set_self (by rw [List.length_set]; exact h1_kl), Option.getD_some,
        hil_def, List.getElem?_eq_getElem hlv_lt, Option.getD_some]
      exact Nat.le_refl _
    · by_cases hk_i : k = idx
      · subst hk_i
        rw [List.getElem?_set_ne h1_ne_idx, List.getElem?_set_self hi_kl, Option.getD_some]
        have h1le := hall_le 1 (Nat.le_refl 1) hi_gt
        rw [List.getElem?_eq_getElem h1_kl, Option.getD_some] at h1le
        exact Nat.le_trans h1le (Nat.le_of_lt hgt)
      · rw [List.getElem?_set_ne (Ne.symm hk_1), List.getElem?_set_ne (Ne.symm hk_i)]
        exact Nat.le_trans (hall_le k hk1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk_lt) hk_i))
          (Nat.le_of_lt hgt)

private theorem k2a_jlvl_exit_lits {kl0 klc : List (BitVec 32)} {uip : BitVec 32}
    {nkl effV : Nat} (hnkl_pos : 1 ≤ nkl) (hnkl_le : nkl ≤ effV)
    (hkl0_len : kl0.length = effV) (hklc_len : klc.length = effV)
    (hklc0 : klc[0]? = some uip)
    (hbwd : ∀ k, 1 ≤ k → k < nkl → ∃ k', 1 ≤ k' ∧ k' < nkl ∧ kl0[k]? = klc[k']?) :
    ∀ x ∈ uip.toNat :: ((kl0.take nkl).drop 1).map BitVec.toNat,
      x ∈ (klc.take nkl).map BitVec.toNat := by
  have hmem_of_idx : ∀ k < nkl,
      (klc[k]?.getD 0#32).toNat ∈ (klc.take nkl).map BitVec.toNat := fun k hk => by
    have hk_len : k < klc.length := hklc_len ▸ Nat.lt_of_lt_of_le hk hnkl_le
    rw [List.mem_map]
    exact ⟨klc[k]'hk_len, List.mem_take_iff_getElem.mpr ⟨k, Nat.lt_min.mpr ⟨hk, hk_len⟩, rfl⟩,
      by simp only [List.getElem?_eq_getElem hk_len, Option.getD_some]⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx_tl
  · have h0 := hmem_of_idx 0 hnkl_pos; rwa [hklc0, Option.getD_some] at h0
  · rw [List.mem_map] at hx_tl; obtain ⟨b, hb, rfl⟩ := hx_tl
    rw [List.mem_iff_getElem] at hb; obtain ⟨k, hk, rfl⟩ := hb
    have hk1 : k + 1 < nkl := by
      simp only [List.length_drop, List.length_take, hkl0_len, Nat.min_eq_left hnkl_le] at hk
      exact Nat.add_lt_of_lt_sub hk
    have hk1_len : k + 1 < kl0.length := hkl0_len ▸ Nat.lt_of_lt_of_le hk1 hnkl_le
    have hb_eq : (((kl0.take nkl).drop 1)[k]'hk) = kl0[k + 1]?.getD 0#32 := by
      simp only [List.getElem_drop, List.getElem_take]
      rw [List.getElem?_eq_getElem hk1_len, Option.getD_some]; congr 1; exact Nat.add_comm 1 k
    rw [hb_eq]
    obtain ⟨j, _, hj_lt, hjeq⟩ := hbwd (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk1
    rw [hjeq]; exact hmem_of_idx j hj_lt

private theorem k2a_jlvl_swap {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stF : KittenState} {uip : BitVec 32} {R : Mem 64 → Prop} {mf : Mem 64}
    {cont : BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (hE : E.Valid) (hmv : ks.max_v = E.mv32) (hlvl_pos : 0 < ks.lvl.toNat)
    (hinvF : KittenInv E.cap P stF) (hsyncF : KittenTrailSynced stF)
    (hpresF : KittenAnaPreserved ks stF) (htlF : kittenTailEq E.cap ks stF)
    (hnkl_pos : 1 ≤ stF.nkl.toNat) (_hnkl_le : stF.nkl.toNat ≤ stF.nv.toNat)
    (hkl_ntF : ∀ k, 1 ≤ k → k < stF.nkl.toNat →
      let l := (stF.kl[k]?.getD 0#32).toNat
      l < 2 * stF.nv.toNat ∧ (stF.lvlArr[l / 2]?.getD 0#32).toNat < stF.lvl.toNat ∧
      stF.vals[l]? = some 2#8)
    (hmf : K2AnaBox E kPtr stF R mf)
    (hcont : ∀ (jlvl : BitVec 32) (stSw : KittenState) (m4 : Mem 64),
      jlvl.toNat < ks.lvl.toNat →
      (stF.nkl.toNat = 1 → jlvl = 0#32) →
      KittenInv E.cap P stSw → KittenTrailSynced stSw → KittenAnaPreserved ks stSw →
      kittenTailEq E.cap ks stSw → stSw.nkl = stF.nkl → stSw.nana = stF.nana →
      stSw.ana = stF.ana → stSw.alen = stF.alen → stSw.hdrTail = stF.hdrTail →
      stSw.arena = stF.arena → stSw.kl[0]? = some uip →
      (∀ x ∈ uip.toNat :: ((stF.kl.take stF.nkl.toNat).drop 1).map BitVec.toNat,
        x ∈ (stSw.kl.take stSw.nkl.toNat).map BitVec.toNat) →
      (∀ k, 1 ≤ k → k < stSw.nkl.toNat →
        let l := (stSw.kl[k]?.getD 0#32).toNat
        l < 2 * stSw.nv.toNat ∧ (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
        stSw.vals[l]? = some 2#8) →
      K2AnaBox E kPtr stSw R m4 → wp Γ Q X (cont stF.nkl jlvl) m4) :
    wp Γ Q X (k2aJlvlSwapExpr E kPtr uip cont) mf := by
  have hev := kittenSub_effV_bounds hE
  have hmvF : stF.max_v = E.mv32 := hpresF.max_v.trans hmv
  have hshF := kittenInv_shapes_at hE hinvF hmvF
  have hclF := kittenInv_clauses_at hE hinvF hmvF
  have hklF_len : stF.kl.length = E.effV := hshF.kl_len
  have hkl0_len : 0 < stF.kl.length := hklF_len ▸ Nat.lt_of_lt_of_le (by decide : 0 < 256) hev.1
  let stKl0 : KittenState := { stF with kl := stF.kl.set 0 uip }
  dsimp only [k2aJlvlSwapExpr, k2aJlvlSwapSub]
  refine ka_wp_st32_s (ka_st_kl uip hkl0_len hmf) (by decide) rfl fun mKl0 hmKl0 =>
    ka_wp_ld32 (ka_ld_hdr (ks := stKl0) (ka_hdr_lt25 stKl0 (by decide)) hmKl0) rfl ?_
  let JlInv : (BitVec 32 × BitVec 32 × List (BitVec 32)) → Mem 64 → Prop := fun t m =>
    1 ≤ t.2.1.toNat ∧ t.2.1.toNat ≤ stF.nkl.toNat ∧ t.1.toNat < ks.lvl.toNat ∧
    (t.2.1.toNat = 1 → t.1 = 0#32) ∧
    t.2.2.length = E.effV ∧ t.2.2[0]? = some uip ∧
    (∀ k, 1 ≤ k → k < stF.nkl.toNat →
      ∃ k', 1 ≤ k' ∧ k' < stF.nkl.toNat ∧ t.2.2[k]? = stF.kl[k']?) ∧
    (∀ k, 1 ≤ k → k < stF.nkl.toNat →
      ∃ k', 1 ≤ k' ∧ k' < stF.nkl.toNat ∧ stF.kl[k]? = t.2.2[k']?) ∧
    (∀ k, 1 ≤ k → k < t.2.1.toNat →
      (stF.lvlArr[(t.2.2[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ t.1.toNat) ∧
    K2AnaBox E kPtr { stF with kl := t.2.2 } R m
  refine wp_while_state (ts := [i32, i32])
    (α := BitVec 32 × BitVec 32 × List (BitVec 32)) (fun t => (t.1, t.2.1, ()))
    (fun t => stF.nkl.toNat - t.2.1.toNat) JlInv ?_ ?_
  · intro L3 hL3
    exact wp_jump_state
      (proj := fun t : BitVec 32 × BitVec 32 × List (BitVec 32) => (t.1, t.2.1, ()))
      (0#32, 1#32, stKl0.kl) rfl (hL3 (0#32, 1#32, stKl0.kl) mKl0
        ⟨Nat.le_refl 1, hnkl_pos, hlvl_pos, fun _ => rfl,
         List.length_set.trans hklF_len, List.getElem?_set_self hkl0_len,
         fun k hk1 hk_lt => ⟨k, hk1, hk_lt, List.getElem?_set_ne (Nat.ne_of_lt hk1)⟩,
         fun k hk1 hk_lt => ⟨k, hk1, hk_lt, (List.getElem?_set_ne (Nat.ne_of_lt hk1)).symm⟩,
         fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1), hmKl0⟩)
  · rintro L3 ⟨jlvl, i, klc⟩ m_i
      ⟨hi1, hi_le, hj_lt, hi1_eq0, hklc_len, hklc0, hfwd, hbwd, hall_le, hm_i⟩ ih3
    rw [Blocks.get_here]
    dsimp only [JlInv] at hi1 hi_le hj_lt hi1_eq0 hklc_len hklc0 hfwd hbwd hall_le hm_i ih3 ⊢
    refine ka_jnz_ult (fun hi_lt => ?_) (fun hi_f => ?_)
    · have hi_mv : i.toNat < E.effV := Nat.lt_of_lt_of_le hi_lt hclF.nkl_le
      have hi_kl : i.toNat < klc.length := hklc_len ▸ hi_mv
      obtain ⟨k', hk'1, hk'lt, hk'eq⟩ := hfwd i.toNat hi1 hi_lt
      have hnt := hkl_ntF k' hk'1 hk'lt; dsimp only at hnt
      have hl_eq : klc[i.toNat]'hi_kl = stF.kl[k']?.getD 0#32 := by
        have hk'_len : k' < stF.kl.length := hklF_len ▸ Nat.lt_of_lt_of_le hk'lt hclF.nkl_le
        rw [← Option.some_inj, ← List.getElem?_eq_getElem hi_kl, hk'eq,
          List.getElem?_eq_getElem hk'_len, Option.getD_some]
      have hl_div : ((klc[i.toNat]'hi_kl) >>> 1).toNat = (klc[i.toNat]'hi_kl).toNat / 2 := by
        rw [hl_eq]; exact (k1_bv32_div2_lt hnt.1).1
      have hlv_lt : (klc[i.toNat]'hi_kl).toNat / 2 < stF.lvlArr.length :=
        hshF.lvlArr_len ▸ hl_eq ▸ ka_div2_lt hnt.1 hclF.nv_le
      have hi1_add : (i + 1#32).toNat = i.toNat + 1 :=
        ka_add1 hi_mv (Nat.lt_of_le_of_lt hev.2.1 (by decide))
      have hi1_ne1 : (i + 1#32).toNat = 1 → False := fun h => by
        rw [hi1_add] at h; exact Nat.ne_of_gt hi1 (Nat.succ.inj h)
      let il := stF.lvlArr[(klc[i.toNat]'hi_kl).toNat / 2]'hlv_lt
      have hil_lt : il.toNat < ks.lvl.toNat := by
        dsimp only [il]
        have h1 : (klc[i.toNat]'hi_kl).toNat / 2 = (stF.kl[k']?.getD 0#32).toNat / 2 := by
          rw [hl_eq]
        have h2 := hnt.2.1; rw [hpresF.lvl] at h2
        have hlv_k' : (stF.kl[k']?.getD 0#32).toNat / 2 < stF.lvlArr.length :=
          hshF.lvlArr_len ▸ ka_div2_lt hnt.1 hclF.nv_le
        rw [List.getElem?_eq_getElem hlv_k', Option.getD_some] at h2
        simpa only [h1] using h2
      refine ka_wp_ld32 (ka_ld_kl (ks := { stF with kl := klc }) hi_kl hm_i) rfl <|
        head_wp_lshr_imm rfl rfl <|
        ka_wp_ld32 (ka_ld_lvl (ks := { stF with kl := klc }) hlv_lt hm_i) hl_div <|
        wp_unroll_group fun J3 hJ3 => ?_
      have hstep : ∀ (jl' : BitVec 32) (klc' : List (BitVec 32)) (m' : Mem 64),
          JlInv (jl', i + 1#32, klc') m' → J3 (jl', ()) m' := fun jl' klc' m' hinv' =>
        hJ3 (jl', ()) m' <| by
          rw [Blocks.get_here]
          exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            ih3 (jl', i + 1#32, klc') m'
              (show stF.nkl.toNat - (i + 1#32).toNat < stF.nkl.toNat - i.toNat from
                hi1_add ▸ ka_sub_lt hi_lt) hinv'
      refine ka_jnz_ugt (fun hgt => ?_) (fun hle => ?_)
      · refine wp_unroll_group fun Jsw hJsw => ?_
        have hsw_done : ∀ (klc' : List (BitVec 32)) (m' : Mem 64),
            JlInv (il, i + 1#32, klc') m' → Jsw () m' := fun klc' m' hinv' =>
          hJsw () m' (by rw [Blocks.get_here]; exact head_wp_jump rfl rfl <| hstep il klc' m' hinv')
        refine ka_jnz_ugt_i (fun hi_gt => ?_) (fun hi_le1 => ?_)
        · have h1_kl : 1 < klc.length :=
            hklc_len ▸ Nat.lt_of_lt_of_le (by decide : 1 < 256) hev.1
          have h1_kl' : 1 < (klc.set i.toNat (klc[1]'h1_kl)).length := by
            rw [List.length_set]; exact h1_kl
          let klc' := (klc.set i.toNat (klc[1]'h1_kl)).set 1 (klc[i.toNat]'hi_kl)
          refine ka_wp_ptr32 (i := i.toNat) rfl <|
            ka_wp_ld32_s (ka_ld_kl (ks := { stF with kl := klc }) h1_kl hm_i) (by decide) <|
            ka_wp_st (ka_st_kl (ks := { stF with kl := klc }) (klc[1]'h1_kl) hi_kl hm_i) rfl
              fun mSw1 hmSw1 =>
            ka_wp_st32_s (ka_st_kl (ks := { stF with kl := klc.set i.toNat (klc[1]'h1_kl) })
              (klc[i.toNat]'hi_kl) h1_kl' hmSw1) (by decide) rfl fun mSw hmSw =>
            head_wp_jump rfl rfl <| ?_
          obtain ⟨hklc'_len, hklc'0, hfwd', hbwd', hall_le'⟩ :=
            k2a_jlvl_swap_perm hklc_len hklc0 hi_gt hi_lt hk'1 hk'lt hk'eq rfl hgt hfwd hbwd hall_le
          exact hsw_done klc' mSw
            ⟨hi1_add ▸ Nat.succ_le_succ (Nat.zero_le _), hi1_add ▸ hi_lt, hil_lt,
             fun h => False.elim (hi1_ne1 h), hklc'_len, hklc'0, hfwd', hbwd',
             fun k hk1 hk_lt => hall_le' k hk1 (hi1_add ▸ hk_lt), hmSw⟩
        · have hi_eq1 : i.toNat = 1 := Nat.le_antisymm hi_le1 hi1
          exact head_wp_jump rfl rfl <| hsw_done klc m_i
            ⟨hi1_add ▸ Nat.succ_le_succ (Nat.zero_le _), hi1_add ▸ hi_lt, hil_lt,
             fun h => False.elim (hi1_ne1 h), hklc_len, hklc0, hfwd, hbwd,
             fun k hk1 hk_lt => by
               have hke : k = i.toNat := by
                 rw [hi1_add] at hk_lt
                 exact Nat.le_antisymm (Nat.lt_succ_iff.mp hk_lt) (hi_eq1 ▸ hk1)
               subst hke
               rw [List.getElem?_eq_getElem hi_kl, Option.getD_some]
               dsimp only [il]
               rw [List.getElem?_eq_getElem hlv_lt, Option.getD_some]
               exact Nat.le_refl _,
             hm_i⟩
      · exact head_wp_jump rfl rfl <| hstep jlvl klc m_i
          ⟨hi1_add ▸ Nat.succ_le_succ (Nat.zero_le _), hi1_add ▸ hi_lt, hj_lt,
           fun h => False.elim (hi1_ne1 h), hklc_len, hklc0, hfwd, hbwd,
           fun k hk1 hk_lt => by
             have hk_lt' : k < i.toNat + 1 := hi1_add ▸ hk_lt
             by_cases hki : k = i.toNat
             · subst hki
               rw [List.getElem?_eq_getElem hi_kl, Option.getD_some]
               dsimp only [il] at hle
               rw [List.getElem?_eq_getElem hlv_lt, Option.getD_some]
               exact hle
             · exact hall_le k hk1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk_lt') hki),
           hm_i⟩
    · have hi_eq : i.toNat = stF.nkl.toNat := Nat.le_antisymm hi_le hi_f
      let stSw : KittenState := { stF with kl := klc }
      have hshSw : stSw.ShapesOk E := { hshF with kl_len := hklc_len }
      have hpresSwF : KittenAnaPreserved stF stSw := kittenAnaPreserved_frame _
      have htlSwF : kittenTailEq E.cap stF stSw :=
        ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      have ⟨hinvSw, hsyncSw⟩ := k1a_inv_of_ana_clean hE hinvF hmvF hsyncF hshSw hpresSwF
        hclF.alen_le hclF.nkl_le hclF.nana_le hclF.flags_clean hclF.nunits_le hclF.units_ok
        hclF.fail_cid_ok
      exact hcont jlvl stSw m_i hj_lt (fun h1 => hi1_eq0 (hi_eq.trans h1))
        hinvSw hsyncSw (kittenAnaPreserved_trans hpresF hpresSwF)
        (kittenTailEq_trans htlF htlSwF) rfl rfl rfl rfl rfl rfl hklc0
        (k2a_jlvl_exit_lits hnkl_pos hclF.nkl_le hklF_len hklc_len hklc0 hbwd)
        (fun k hk1 hk_lt => by
          obtain ⟨k', hk'1, hk'lt, hk'eq⟩ := hfwd k hk1 hk_lt
          have h := hkl_ntF k' hk'1 hk'lt
          dsimp only [stSw] at *
          exact ⟨hk'eq ▸ h.1, hall_le k hk1 (hi_eq ▸ hk_lt), hk'eq ▸ h.2.2⟩)
        hm_i

/-! ## 4. Phase 3 (`nkl == 1` vs `nkl >= 2` Watch & Assign) -/

private theorem k2a_hdr28_eq (ks : KittenState) (h : ks.hdrTail.length = 7) :
    (kittenHdrWords ks)[28]'(by rw [kittenHdrWords_length h]; decide) =
      ks.hdrTail[3]?.getD 0#32 := by
  have h3 : 3 < ks.hdrTail.length := by rw [h]; decide
  rw [List.getElem?_eq_getElem h3, Option.getD_some]; rfl

private theorem k2a_hdr29_eq (ks : KittenState) (h : ks.hdrTail.length = 7) :
    (kittenHdrWords ks)[29]'(by rw [kittenHdrWords_length h]; decide) =
      ks.hdrTail[4]?.getD 0#32 := by
  have h4 : 4 < ks.hdrTail.length := by rw [h]; decide
  rw [List.getElem?_eq_getElem h4, Option.getD_some]; rfl

private noncomputable def k2aUnitOrWatchExpr (E : KittenSub) (kPtr : BitVec 64)
    (uip nkl nc : BitVec 32) : Expr Val Cont [.bool] :=
  k2aUnitOrWatchSub kPtr E.mv32 E.mc32 (kPtr + BitVec.ofNat 64 (4 * E.oKl))
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) uip nkl nc

private theorem k2a_bt_clause_false_or_uip {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stQ stSw stBt : KittenState} {uip jlvl old_nc : BitVec 32}
    (hE : E.Valid) (hinvBt : KittenInv E.cap P stBt) (hmvBt : stBt.max_v = E.mv32)
    (hsyncBt : KittenTrailSynced stBt) (_hshBt : stBt.ShapesOk E) (_hshQ : stQ.ShapesOk E)
    (hlits_Bt : kittenClauseLits stBt old_nc.toNat =
      (stQ.kl.take stBt.nkl.toNat).map BitVec.toNat)
    (hkl_eq : stQ.kl = stSw.kl) (hsw_nkl : stBt.nkl = stSw.nkl) (hsw0 : stSw.kl[0]? = some uip)
    (hnkl_pos : 1 ≤ stSw.nkl.toNat)
    (hsw_nt : ∀ k, 1 ≤ k → k < stSw.nkl.toNat →
      let l := (stSw.kl[k]?.getD 0#32).toNat
      l < 2 * stSw.nv.toNat ∧ (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
      stSw.vals[l]? = some 2#8)
    (hsw_nv : stSw.nv = ks.nv) (_hbt_nv : stBt.nv = ks.nv) (hsw_la : stSw.lvlArr = ks.lvlArr)
    (hvals_Q : stQ.vals = stSw.vals)
    (hkl_bt_trl : ∀ l < 2 * ks.nv.toNat, stQ.vals[l]? = some 2#8 →
      (ks.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      ∃ j < stBt.trl_end.toNat, (stBt.trl[j]?.getD 0#32).toNat = l ^^^ 1) :
    uip.toNat ∈ kittenClauseLits stBt old_nc.toNat ∧
    (∀ x ∈ kittenClauseLits stBt old_nc.toNat, x = uip.toNat ∨ stBt.vals[x]? = some 2#8) := by
  have _ := kittenInv_clauses_at hE hinvBt hmvBt
  have hbt_pos : 0 < stBt.nkl.toNat := hsw_nkl ▸ hnkl_pos
  refine ⟨?_, ?_⟩
  · rw [hlits_Bt, List.mem_map]
    refine ⟨uip, List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hbt_pos, hkl_eq, hsw0]), rfl⟩
  · intro x hx
    rw [hlits_Bt, List.mem_map] at hx
    rcases hx with ⟨bv, hbv, rfl⟩
    rw [List.mem_iff_getElem?] at hbv
    obtain ⟨k, hbv_eq⟩ := hbv
    have hk_nkl : k < stBt.nkl.toNat := by
      by_cases h : k < stBt.nkl.toNat
      · exact h
      · have hc := hbv_eq; rw [List.getElem?_take, k1a_ite_f h] at hc; cases hc
    have hbv_q : stQ.kl[k]? = some bv := by rwa [List.getElem?_take_of_lt hk_nkl] at hbv_eq
    by_cases hk0 : k = 0
    · subst hk0; rw [hkl_eq, hsw0] at hbv_q; left; cases hbv_q; rfl
    · right
      have hnt := hsw_nt k (Nat.pos_of_ne_zero hk0) (hsw_nkl ▸ hk_nkl)
      have hgetk : (stSw.kl[k]?.getD 0#32).toNat = bv.toNat := by
        rw [← hkl_eq, hbv_q, Option.getD_some]
      rw [hgetk] at hnt
      obtain ⟨j, hj_lt, hj_eq⟩ := hkl_bt_trl bv.toNat (hsw_nv ▸ hnt.1)
        (hvals_Q ▸ hnt.2.2) (hsw_la ▸ hnt.2.1)
      have hj_tr := (hsyncBt j hj_lt).2
      have hxx : (bv.toNat ^^^ 1) ^^^ 1 = bv.toNat := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_xor]
        cases bv.toNat.testBit i <;> cases (1 : Nat).testBit i <;> rfl
      rw [hj_eq, hxx] at hj_tr
      exact hj_tr

private theorem k2a_unit_or_watch_assign {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stQ stSw stBt : KittenState} {uip jlvl old_nc : BitVec 32}
    {R : Mem 64 → Prop} {mBt : Mem 64}
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid) (hinvQ : KittenInv E.cap P stQ) (hmvQ : stQ.max_v = E.mv32)
    (hshQ : stQ.ShapesOk E) (hncQ : stQ.nc = old_nc) (hq_nv : stQ.nv = ks.nv)
    (hinvBt : KittenInv E.cap P stBt) (hmvBt : stBt.max_v = E.mv32)
    (hsyncBt : KittenTrailSynced stBt)
    (hhtl_bt : kittenTailEq E.cap ks stBt) (hlvlBt : stBt.lvl = jlvl)
    (hbt_nv : stBt.nv = ks.nv) (hbt_nass : stBt.nassump = ks.nassump)
    (hbt_ass : stBt.assump = ks.assump) (hbt_inc : stBt.incons = ks.incons)
    (hbt_st : stBt.status = ks.status) (hbt_nq : stBt.neq = ks.neq)
    (hbt_wh : stBt.whead = stQ.whead) (hbt_wn : stBt.wnext = stQ.wnext)
    (hbt_wt : stBt.wtail = stQ.wtail)
    (hnkl_pos : 1 ≤ stBt.nkl.toNat) (hnc_lt_E : old_nc.toNat < E.maxCl)
    (hnc_lt_Bt : old_nc.toNat < stBt.nc.toNat)
    (hsz_Bt : kittenClauseSize stBt old_nc.toNat = stBt.nkl.toNat)
    (hlits_Bt : kittenClauseLits stBt old_nc.toNat =
      (stQ.kl.take stBt.nkl.toNat).map BitVec.toNat)
    (har_0 : (stBt.arena[kittenClauseOff stBt old_nc.toNat]?.getD 0#32).toNat =
      (stBt.kl[0]?.getD 0#32).toNat)
    (har_1 : 2 ≤ stBt.nkl.toNat →
      (stBt.arena[kittenClauseOff stBt old_nc.toNat + 1]?.getD 0#32).toNat =
        (stBt.kl[1]?.getD 0#32).toNat)
    (hkl_eq_Q : stQ.kl = stSw.kl) (hkl_eq_Bt : stBt.kl = stSw.kl)
    (hnkl_eq : stBt.nkl = stSw.nkl) (hsw0 : stSw.kl[0]? = some uip)
    (hsw_nt : ∀ k, 1 ≤ k → k < stSw.nkl.toNat →
      let l := (stSw.kl[k]?.getD 0#32).toNat
      l < 2 * stSw.nv.toNat ∧ (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
      stSw.vals[l]? = some 2#8)
    (hsw_nv : stSw.nv = ks.nv) (hsw_la : stSw.lvlArr = ks.lvlArr)
    (hvals_Q : stQ.vals = stSw.vals) (hj_lt : jlvl.toNat < ks.lvl.toNat)
    (huip_lt_k : uip.toNat < 2 * ks.nv.toNat) (huip_v0 : stBt.vals[uip.toNat]? = some 0#8)
    (hno_uip : ¬ ∃ i < stBt.trl_end.toNat,
      (stBt.trl[i]?.getD 0#32).toNat / 2 = uip.toNat / 2)
    (hte_lt_nv : stBt.trl_end.toNat < stBt.nv.toNat)
    (hdec_ks : ∀ d ∈ kittenTrailDecisions stBt, ∃ i < ks.trl_end.toNat,
      (ks.trl[i]?.getD 0#32).toNat = d ∧ d ∈ kittenTrailDecisions ks ∧
      (ks.lvlArr[d / 2]?.getD 0#32).toNat ≤ jlvl.toNat)
    (hA2_bt : ∀ i < ks.trl_end.toNat,
      (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      i < stBt.trl_end.toNat ∧ stBt.trl[i]? = ks.trl[i]? ∧
      stBt.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? =
        ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?)
    (hkl_bt_trl : ∀ l < 2 * ks.nv.toNat, stQ.vals[l]? = some 2#8 →
      (ks.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      ∃ j < stBt.trl_end.toNat, (stBt.trl[j]?.getD 0#32).toNat = l ^^^ 1)
    (hmBt : (kittenMem E kPtr stBt ⋆ R) mBt)
    (hQ : ∀ ok ks' m', KittenAnalyzePost E P ks ks' ok →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (k2aUnitOrWatchExpr E kPtr uip stBt.nkl old_nc) mBt := by
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hmv_nat : E.mv32.toNat = E.effV := kittenSub_mv32_toNat hE
  have hshBt := kittenInv_shapes_at hE hinvBt hmvBt
  have hclBt := kittenInv_clauses_at hE hinvBt hmvBt
  have hnc_ne : old_nc ≠ 0xFFFFFFFF#32 := fun heq => by
    have hlt := Nat.lt_of_lt_of_le hnc_lt_E hmc_b.2
    rw [heq] at hlt; exact absurd hlt (by decide)
  obtain ⟨huip_mem, hlits_f⟩ := k2a_bt_clause_false_or_uip hE hinvBt hmvBt hsyncBt hshBt hshQ
    hlits_Bt hkl_eq_Q hnkl_eq hsw0 (hnkl_eq ▸ hnkl_pos) hsw_nt hsw_nv hbt_nv hsw_la hvals_Q
    hkl_bt_trl
  dsimp only [k2aUnitOrWatchExpr, k2aUnitOrWatchSub]
  refine ka_jnz_eq_i (fun hnkl1 => ?_) (fun hnkl_ne1 => ?_)
  · have hsz1 : kittenClauseSize stBt old_nc.toNat = 1 := by rw [hsz_Bt, hnkl1]; rfl
    have hmBtA : K2AnaBox E kPtr stBt R mBt := kittenMem_to_k2Analyze hmBt
    have hkhBt : (kittenHdrWords stBt).length = 32 := kittenHdrWords_length hshBt.hdrTail_len
    let nu := stBt.hdrTail[4]?.getD 0#32
    let stU := if nu.toNat < E.effV then
      { stBt with
        hdrTail := stBt.hdrTail.set 4 (nu + 1#32)
        units := stBt.units.set nu.toNat old_nc }
      else stBt
    have hmvU : stU.max_v = E.mv32 := by
      dsimp only [stU]; by_cases h : nu.toNat < E.effV <;> simp only [h, ↓reduceIte, hmvBt]
    obtain ⟨hinvU, hsyncU, _, htlU, hnc_lt_U, hu_lvl, hu_nv, hu_te, hu_trl, hu_la,
      hu_rsn, hu_vals, hu_nass, hu_ass, hu_inc, hu_st, hu_nq, hu_lits⟩ :=
      k2a_add_unit_preserves hE hinvBt hmvBt hsyncBt hhtl_bt hnc_lt_Bt hsz1
    refine head_wp_zext (va := E.mc32) rfl (by decide) <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_shl_imm (va := E.mv32) (c := 1) rfl rfl <|
      head_wp_zext (va := E.mv32 <<< (1 : Nat)) rfl (by decide) <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      ka_wp_ld32 (ka_ld_hdr (i := 29) (by rw [hkhBt]; decide) hmBtA) rfl ?_
    dsimp only [Arg.val, Prod.fst]
    rw [k2a_hdr29_eq stBt hshBt.hdrTail_len, k1_ptr_units_step kPtr hE]
    refine wp_unroll_group fun Js hJs => ?_
    have hrunJs : ∀ mU, K2AnaBox E kPtr stU R mU → Js () mU := fun mU hmU =>
      hJs () mU <| by
        rw [Blocks.get_here]
        refine wp_call_of_spec _ _
          (hAssign (kPtr, uip, old_nc, ()) mU _ _
            ⟨E, P, stU, R, hE, hinvU, hsyncU, hmvU,
              by rw [hu_nv, hbt_nv]; exact huip_lt_k,
              by rw [hu_te, hu_nv]; exact hte_lt_nv,
              by rw [hu_vals]; exact huip_v0,
              fun _ h => absurd h hnc_ne, fun _ h => absurd h hnc_ne,
              Or.inr ⟨hnc_lt_U, by
                rw [hu_lits]; intro x hx
                rcases hlits_f x hx with h | h
                · exact Or.inl h
                · exact Or.inr (by rw [hu_vals]; exact h),
                by rw [hu_lits]; exact huip_mem⟩,
              k2Analyze_to_kittenMem hmU, ?_⟩)
        intro ksFin mFin hAssignPost hmFin
        exact head_wp_ret rfl <| hQ true ksFin mFin
          (k2a_assignPost_finish hE hinvU hmvU htlU hAssignPost hnc_ne
            (hu_nv.trans hbt_nv) (hu_nass.trans hbt_nass) (hu_ass.trans hbt_ass)
            (hu_inc.trans hbt_inc) (hu_st.trans hbt_st) (hu_nq.trans hbt_nq)
            (hu_lvl.trans hlvlBt) hu_te hu_trl hu_la hu_rsn hj_lt huip_lt_k hte_lt_nv
            hbt_nv hno_uip hdec_ks hA2_bt) hmFin
    refine ka_jnz_ult (fun hnu_t => ?_) (fun hnu_f => ?_)
    · have hnu_lt : nu.toNat < E.effV := hmv_nat ▸ hnu_t
      have hnu_len : nu.toNat < stBt.units.length := hshBt.units_len ▸ hnu_lt
      let stU1 : KittenState := { stBt with units := stBt.units.set nu.toNat old_nc }
      let stU2 : KittenState := { stU1 with hdrTail := stBt.hdrTail.set 4 (nu + 1#32) }
      have hstU_eq : stU = stU2 := by dsimp only [stU, stU2, stU1]; exact k1a_ite_t hnu_lt
      refine ka_wp_st32 (ka_st_units old_nc hnu_len hmBtA) rfl rfl fun mU1 hmU1 =>
        ka_wp_ptr32 (i := 29) rfl <|
        head_wp_add rfl rfl <|
        ka_wp_st (ka_st_hdr (i := 29) (nu + 1#32)
          (by rw [kittenHdrWords_length (ks := stU1) hshBt.hdrTail_len]; decide) hmU1 stU2
          (k2a_hdr_set_nunits stU1 (nu + 1#32) hshBt.hdrTail_len rfl) rfl) rfl fun mU hmU =>
        head_wp_jump rfl rfl <| hrunJs mU (hstU_eq ▸ hmU)
    · have hnu_ge : ¬ nu.toNat < E.effV := Nat.not_lt.mpr (hmv_nat ▸ hnu_f)
      have hstU_eq : stU = stBt := by dsimp only [stU]; exact k1a_ite_f hnu_ge
      exact head_wp_jump rfl rfl <| hrunJs mBt (hstU_eq ▸ hmBtA)
  · have hnkl_ge2 : 2 ≤ stBt.nkl.toNat :=
      Nat.lt_of_le_of_ne hnkl_pos fun h => hnkl_ne1 (BitVec.eq_of_toNat_eq h.symm)
    have hsz_ge2 : 2 ≤ kittenClauseSize stBt old_nc.toNat := hsz_Bt ▸ hnkl_ge2
    have hkl_lenBt : stBt.kl.length = E.effV := hshBt.kl_len
    have hl0_lt_Bt : 0 < stBt.kl.length :=
      hkl_lenBt ▸ Nat.lt_of_lt_of_le (by decide : 0 < 256) hev.1
    have hl1_lt_Bt : 1 < stBt.kl.length :=
      hkl_lenBt ▸ Nat.lt_of_lt_of_le (by decide : 1 < 256) hev.1
    let l0 := stBt.kl[0]?.getD 0#32
    let l1 := stBt.kl[1]?.getD 0#32
    have hl0_eq : stBt.kl[0]'hl0_lt_Bt = l0 := by
      dsimp only [l0]; rw [List.getElem?_eq_getElem hl0_lt_Bt, Option.getD_some]
    have hl1_eq : stBt.kl[1]'hl1_lt_Bt = l1 := by
      dsimp only [l1]; rw [List.getElem?_eq_getElem hl1_lt_Bt, Option.getD_some]
    have hl0_uip : l0 = uip := by dsimp only [l0]; rw [hkl_eq_Bt, hsw0]; rfl
    have hl0_lt : l0.toNat < 2 * stBt.nv.toNat := by rw [hl0_uip, hbt_nv]; exact huip_lt_k
    have hl1_lt : l1.toNat < 2 * stBt.nv.toNat := by
      dsimp only [l1]; rw [hbt_nv, hkl_eq_Bt, ← hsw_nv]
      exact (hsw_nt 1 (Nat.le_refl 1) (hnkl_eq ▸ hnkl_ge2)).1
    have hnv_le : stBt.nv.toNat ≤ E.effV := hclBt.nv_le
    have hl0_ev : l0.toNat < 2 * E.effV := Nat.lt_of_lt_of_le hl0_lt (Nat.mul_le_mul_left 2 hnv_le)
    have hl1_ev : l1.toNat < 2 * E.effV := Nat.lt_of_lt_of_le hl1_lt (Nat.mul_le_mul_left 2 hnv_le)
    have hnc_32k : old_nc.toNat < 32768 := Nat.lt_of_lt_of_le hnc_lt_E hmc_b.2
    have hw0_ge : 2 * old_nc.toNat ≤ (old_nc <<< 1#32).toNat :=
      show 2 * old_nc.toNat ≤ (old_nc <<< (1 : Nat)).toNat from ka_shl1 hnc_32k ▸ Nat.le_refl _
    have hw1_ge : 2 * old_nc.toNat ≤ ((old_nc <<< 1#32) ||| 1#32).toNat :=
      ka_shl1_or1 hnc_32k ▸ Nat.le_succ _
    have hwt0 := k2a_watch_wtail_pre (l := l0) hE hinvQ hmvQ hncQ hnc_lt_E hbt_wt
      (by rw [hq_nv, ← hbt_nv]; exact hl0_lt) hw0_ge
    have hwt1 := k2a_watch_wtail_pre (l := l1) hE hinvQ hmvQ hncQ hnc_lt_E hbt_wt
      (by rw [hq_nv, ← hbt_nv]; exact hl1_lt) hw1_ge
    have hl1_mem : l1.toNat ∈ kittenClauseLits stBt old_nc.toNat := by
      rw [hlits_Bt, List.mem_map]
      refine ⟨l1, List.mem_of_getElem? (by
        rw [List.getElem?_take_of_lt hnkl_ge2, hkl_eq_Q, ← hkl_eq_Bt]
        dsimp only [l1]; rw [List.getElem?_eq_getElem hl1_lt_Bt]; rfl), rfl⟩
    have hmBtA : K2AnaBox E kPtr stBt R mBt := kittenMem_to_k2Analyze hmBt
    refine ka_wp_ld32_s (ka_ld_kl hl0_lt_Bt hmBtA) (by decide) <|
      ka_wp_ld32_s (ka_ld_kl hl1_lt_Bt hmBtA) (by decide) ?_
    rw [hl0_eq, hl1_eq]
    refine wp_call_of_spec _ _
      (hWatch (kPtr, old_nc, l0, l1, ()) mBt _ _
        ⟨E, stBt, R, hE, hshBt, hmvBt, hclBt.max_cl_eq, hnc_lt_E, hl0_ev, hl1_ev,
          hwt0, hwt1, hmBt, ?_⟩)
    intro mW hmW
    let stW := kittenWatchStep stBt old_nc l0 l1
    obtain ⟨hinvW, hsyncW, _, htlW⟩ := k2a_watch_step_preserves_inv hE hinvQ hinvBt hmvBt
      hsyncBt hhtl_bt hncQ hnc_lt_Bt (by rw [hbt_nv, hq_nv]) hbt_wh hbt_wn
      hbt_wt hl0_lt hl1_lt hsz_ge2 (hl0_uip ▸ huip_mem) hl1_mem har_0 (har_1 hnkl_ge2)
    refine wp_call_of_spec _ _
      (hAssign (kPtr, uip, old_nc, ()) mW _ _
        ⟨E, P, stW, R, hE, hinvW, hsyncW, hmvBt,
          by change uip.toNat < 2 * stBt.nv.toNat; rw [hbt_nv]; exact huip_lt_k,
          hte_lt_nv, huip_v0, fun _ h => absurd h hnc_ne, fun _ h => absurd h hnc_ne,
          Or.inr ⟨hnc_lt_Bt, hlits_f, huip_mem⟩, hmW, ?_⟩)
    intro ksFin mFin hAssignPost hmFin
    exact head_wp_ret rfl <| hQ true ksFin mFin
      (k2a_assignPost_finish hE hinvW hmvBt htlW hAssignPost hnc_ne
        hbt_nv hbt_nass hbt_ass hbt_inc hbt_st hbt_nq hlvlBt rfl rfl rfl rfl
        hj_lt huip_lt_k hte_lt_nv hbt_nv hno_uip hdec_ks hA2_bt) hmFin

private noncomputable def k2aLearnTailExpr (E : KittenSub) (kPtr : BitVec 64)
    (uip nkl nc enc_na jlvl : BitVec 32) : Expr Val Cont [.bool] :=
  k2aLearnTailSub kPtr E.mv32 E.mc32 (kPtr + BitVec.ofNat 64 (4 * E.oKl))
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) uip nkl jlvl nc enc_na

private theorem k2a_learn_store_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {stQ : KittenState} {ar7 : List (BitVec 32)}
    {enc_na : BitVec 32} {R : Mem 64 → Prop} {mOff : Mem 64}
    {cont : Expr Val Cont [.bool]}
    (hshQ : stQ.ShapesOk E) (hnc_lt : stQ.nc.toNat < E.maxCl)
    (hmOff : K2AnaBox E kPtr { stQ with
      arena := ar7
      alen := (stQ.alen + (stQ.hdrTail[3]?.getD 0#32)) + stQ.nkl
      clOff := stQ.clOff.set stQ.nc.toNat (stQ.alen + (stQ.hdrTail[3]?.getD 0#32)) } R mOff)
    (hcont : ∀ mPre, K2AnaBox E kPtr { stQ with
      arena := ar7
      alen := (stQ.alen + (stQ.hdrTail[3]?.getD 0#32)) + stQ.nkl
      clOff := stQ.clOff.set stQ.nc.toNat (stQ.alen + (stQ.hdrTail[3]?.getD 0#32))
      clSz := stQ.clSz.set stQ.nc.toNat ((stQ.nkl ||| 16384#32) ||| (enc_na <<< 16#32))
      nc := stQ.nc + 1#32 } R mPre → wp Γ Q X cont mPre) :
    wp Γ Q X (k2aLearnStoreSub kPtr (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
      stQ.nkl stQ.nc enc_na cont) mOff := by
  let l_off := stQ.alen + (stQ.hdrTail[3]?.getD 0#32)
  let stOff : KittenState :=
    { stQ with arena := ar7, alen := l_off + stQ.nkl, clOff := stQ.clOff.set stQ.nc.toNat l_off }
  let csVal := (stQ.nkl ||| 16384#32) ||| (enc_na <<< (16 : Nat))
  let stCs : KittenState := { stOff with clSz := stQ.clSz.set stQ.nc.toNat csVal }
  let stPre : KittenState := { stCs with nc := stQ.nc + 1#32 }
  have hcs_len : stQ.nc.toNat < stOff.clSz.length := hshQ.clSz_len ▸ hnc_lt
  dsimp only [k2aLearnStoreSub]
  exact ka_wp_ptr32 rfl <| head_wp_or rfl rfl <| head_wp_shl_imm (c := 16) rfl rfl <|
    head_wp_or rfl rfl <|
    ka_wp_st (ka_st_clSz (ks := stOff) csVal hcs_len hmOff) rfl fun mCs hmCs =>
    ka_wp_ptr32 (i := 1) rfl <| head_wp_add rfl rfl <|
    ka_wp_st (ka_st_hdr (i := 1) (stQ.nc + 1#32) (ka_hdr_lt25 stCs (by decide)) hmCs stPre rfl rfl)
      rfl hcont

private theorem k2a_learn_ticks_bt {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stQ stSw : KittenState} {ar7 : List (BitVec 32)} {uip jlvl enc_na : BitVec 32}
    {R : Mem 64 → Prop} {mOff : Mem 64}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hBt : Γ.Has "kitten_backtrack" kittenBacktrackSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid) (hinvQ : KittenInv E.cap P stQ) (hmvQ : stQ.max_v = E.mv32)
    (hshQ : stQ.ShapesOk E) (hsyncQ : KittenTrailSynced stQ) (htlQ : kittenTailEq E.cap ks stQ)
    (hnc_lt : stQ.nc.toNat < E.maxCl) (hnkl_pos : 1 ≤ stQ.nkl.toNat)
    (hnant_le : stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat ≤ E.acap)
    (hant_ok : ∀ j < (stQ.hdrTail[3]?.getD 0#32).toNat,
      (stQ.arena[stQ.alen.toNat + j]?.getD 0#32).toNat < stQ.nc.toNat)
    (hfit : stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat + stQ.nkl.toNat ≤ E.acap)
    (har7_len : ar7.length = E.acap)
    (har7_old : ∀ k < stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat, ar7[k]? = stQ.arena[k]?)
    (har7_lits : ∀ k < stQ.nkl.toNat,
      ar7[stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat + k]? = stQ.kl[k]?)
    (hkl_lt : ∀ k < stQ.nkl.toNat, (stQ.kl[k]?.getD 0#32).toNat < 2 * stQ.nv.toNat)
    (hent_klQ : kittenSemEntails P ((stQ.kl.take stQ.nkl.toNat).map BitVec.toNat))
    (henc_le : enc_na.toNat ≤ (stQ.hdrTail[3]?.getD 0#32).toNat) (henc_16 : enc_na.toNat ≤ 65535)
    (hkl_eq_Q : stQ.kl = stSw.kl) (hnkl_eq : stQ.nkl = stSw.nkl) (hsw0 : stSw.kl[0]? = some uip)
    (hsw_nt : ∀ k, 1 ≤ k → k < stSw.nkl.toNat →
      let l := (stSw.kl[k]?.getD 0#32).toNat
      l < 2 * stSw.nv.toNat ∧ (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
      stSw.vals[l]? = some 2#8)
    (hsw_nv : stSw.nv = ks.nv) (hsw_la : stSw.lvlArr = ks.lvlArr)
    (hvals_Q : stQ.vals = stSw.vals) (hj_lt : jlvl.toNat < ks.lvl.toNat)
    (huip_lt_k : uip.toNat < 2 * ks.nv.toNat)
    (huip_lvl_k : ks.lvlArr[uip.toNat / 2]?.getD 0#32 = ks.lvl)
    (hpresSw : KittenAnaPreserved ks stSw) (hstQ_eq : K2AnaQSt stSw stQ)
    (hmOff : K2AnaBox E kPtr { stQ with
      arena := ar7
      alen := (stQ.alen + (stQ.hdrTail[3]?.getD 0#32)) + stQ.nkl
      clOff := stQ.clOff.set stQ.nc.toNat (stQ.alen + (stQ.hdrTail[3]?.getD 0#32)) } R mOff)
    (hQ : ∀ ok ks' m', KittenAnalyzePost E P ks ks' ok →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (k2aLearnTailExpr E kPtr uip stQ.nkl stQ.nc enc_na jlvl) mOff := by
  let nant := stQ.hdrTail[3]?.getD 0#32
  let l_off := stQ.alen + nant
  let stPre : KittenState := { stQ with
    arena := ar7, alen := l_off + stQ.nkl, clOff := stQ.clOff.set stQ.nc.toNat l_off
    clSz := stQ.clSz.set stQ.nc.toNat ((stQ.nkl ||| 16384#32) ||| (enc_na <<< 16#32))
    nc := stQ.nc + 1#32 }
  have hshPre : stPre.ShapesOk E :=
    { hshQ with
      clOff_len := List.length_set.trans hshQ.clOff_len
      clSz_len := List.length_set.trans hshQ.clSz_len
      arena_len := har7_len }
  dsimp only [k2aLearnTailExpr]
  rw [k2aLearnStoreSub_eq]
  refine k2a_learn_store_wp hshQ hnc_lt hmOff fun mPre hmPreB => ?_
  have hmPre' : (kittenMem E kPtr stPre ⋆ R) mPre := k2Analyze_to_kittenMem hmPreB
  refine wp_call_of_spec _ _
    (hAddTicks (kPtr, 1#64, ()) _ _ _ ⟨E, stPre, R, hE, hshPre, hmPre', ?_⟩)
  intro tk' mTk hmTk
  let stL := { stPre with ticks := tk' }
  obtain ⟨hinvL, hsyncL, _, htlL, hnc_lt_L, hoff_L, hsz_L, hlits_L⟩ :=
    k2a_learn_clause_preserves hE hinvQ hmvQ hsyncQ htlQ hnc_lt hnkl_pos hnant_le hant_ok
      hfit har7_len har7_old har7_lits hkl_lt hent_klQ henc_le henc_16
  have hmvL : stL.max_v = E.mv32 := hmvQ
  refine wp_call_of_spec _ _
    (hBt (kPtr, jlvl, ()) mTk _ _
      ⟨E, P, stL, R, ⟨hE, hinvL, hmvL, Or.inr hsyncL⟩, hmTk, ?_⟩)
  rintro stBt mBt hbtPost hmBt
  have ⟨_, _, _, _, hbtPres, htlBt, _, _⟩ := hbtPost
  have htl_bt := kittenTailEq_trans htlL htlBt
  obtain ⟨_, _, _, _, _, _, _, hq_st⟩ := hstQ_eq
  have hstQ_nv : stQ.nv = ks.nv := by rw [hq_st]; exact hpresSw.nv
  have hstQ_te : stQ.trl_end = ks.trl_end := by rw [hq_st]; exact hpresSw.trl_end
  have hstQ_tr : stQ.trl = ks.trl := by rw [hq_st]; exact hpresSw.trl
  have hstQ_la : stQ.lvlArr = ks.lvlArr := by rw [hq_st]; exact hpresSw.lvlArr
  have hstQ_rs : stQ.rsn = ks.rsn := by rw [hq_st]; exact hpresSw.rsn
  have hstQ_nass : stQ.nassump = ks.nassump := by rw [hq_st]; exact hpresSw.nassump
  have hstQ_ass : stQ.assump = ks.assump := by rw [hq_st]; exact hpresSw.assump
  have hstQ_inc : stQ.incons = ks.incons := by rw [hq_st]; exact hpresSw.incons
  have hstQ_st : stQ.status = ks.status := by rw [hq_st]; exact hpresSw.status
  have hstQ_nq : stQ.neq = ks.neq := by rw [hq_st]; exact hpresSw.neq
  obtain ⟨huip_v0, hno_uip, hte_lt_nv, hdec_ks, hA2_bt, hkl_bt_trl⟩ :=
    k2a_bt_uip_ready hE hbtPost (hbtPost.pres.max_v.trans hmvL) hinvL hsyncL hstQ_nv hstQ_te
      hstQ_tr hstQ_la hstQ_rs hj_lt huip_lt_k huip_lvl_k
  have hbt_nkl : stBt.nkl = stQ.nkl := hbtPres.nkl
  have hsz_Bt : kittenClauseSize stBt stQ.nc.toNat = stBt.nkl.toNat := by
    rw [hbt_nkl]; unfold kittenClauseSize; rw [hbtPres.clSz]; exact hsz_L
  have hlits_Bt : kittenClauseLits stBt stQ.nc.toNat =
      (stQ.kl.take stBt.nkl.toNat).map BitVec.toNat := by
    rw [hbt_nkl]; unfold kittenClauseLits kittenClauseOff kittenClauseSize
    rw [hbtPres.clOff, hbtPres.clSz, hbtPres.arena]; exact hlits_L
  have hclQ := kittenInv_clauses_at hE hinvQ hmvQ
  have hacQ : stQ.acap.toNat = E.acap := by
    have hac := kittenSub_acap_bounds hE
    rw [hclQ.acap_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hac.2 (by decide))
  have hloff_toNat : l_off.toNat = stQ.alen.toNat + nant.toNat :=
    (k2a_learn_bounds_check hE hacQ hclQ.nkl_le hnant_le).1
  have har_0 : (stBt.arena[kittenClauseOff stBt stQ.nc.toNat]?.getD 0#32).toNat =
      (stBt.kl[0]?.getD 0#32).toNat := by
    have hco : kittenClauseOff stBt stQ.nc.toNat = l_off.toNat := by
      unfold kittenClauseOff; rw [hbtPres.clOff]; exact hoff_L
    rw [hco, hloff_toNat, hbtPres.arena, hbtPres.kl]
    change (ar7[stQ.alen.toNat + nant.toNat]?.getD 0#32).toNat = (stQ.kl[0]?.getD 0#32).toNat
    have h0 := har7_lits 0 hnkl_pos; rw [Nat.add_zero] at h0; rw [h0]
  have har_1 : 2 ≤ stBt.nkl.toNat →
      (stBt.arena[kittenClauseOff stBt stQ.nc.toNat + 1]?.getD 0#32).toNat =
        (stBt.kl[1]?.getD 0#32).toNat := fun h2 => by
    have hco : kittenClauseOff stBt stQ.nc.toNat = l_off.toNat := by
      unfold kittenClauseOff; rw [hbtPres.clOff]; exact hoff_L
    rw [hco, hloff_toNat, hbtPres.arena, hbtPres.kl]
    change (ar7[stQ.alen.toNat + nant.toNat + 1]?.getD 0#32).toNat = (stQ.kl[1]?.getD 0#32).toNat
    rw [har7_lits 1 (hbt_nkl ▸ h2)]
  rw [← hbt_nkl]
  exact k2a_unit_or_watch_assign hWatch hAssign hE hinvQ hmvQ hshQ rfl hstQ_nv
    hbtPost.inv (hbtPost.pres.max_v.trans hmvL) hbtPost.sync htl_bt hbtPost.lvl_eq
    (hbtPres.nv.trans hstQ_nv)
    (hbtPres.nassump.trans hstQ_nass) (hbtPres.assump.trans hstQ_ass)
    (hbtPres.incons.trans hstQ_inc) (hbtPres.status.trans hstQ_st)
    (hbtPres.neq.trans hstQ_nq) hbtPres.whead hbtPres.wnext hbtPres.wtail
    (hbt_nkl ▸ hnkl_pos) hnc_lt (hbtPres.nc ▸ hnc_lt_L) hsz_Bt hlits_Bt har_0 har_1
    hkl_eq_Q (hbtPres.kl.trans hkl_eq_Q) (hbt_nkl.trans hnkl_eq) hsw0 hsw_nt hsw_nv
    hsw_la hvals_Q hj_lt huip_lt_k huip_v0 hno_uip hte_lt_nv hdec_ks hA2_bt
    (fun l hl hv hlv => hkl_bt_trl l hl hv hlv) hmBt hQ

private noncomputable def k2aPostMtfLearnExpr (E : KittenSub) (kPtr : BitVec 64)
    (uip nkl jlvl : BitVec 32) : Expr Val Cont [.bool] :=
  k2aPostMtfLearnSub kPtr E.mv32 E.mc32 (kPtr + BitVec.ofNat 64 (4 * E.oKl))
    (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
    (kPtr + BitVec.ofNat 64 (4 * E.oArena)) uip nkl jlvl

private theorem k2a_learn_guard_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stQ : KittenState} {R : Mem 64 → Prop} {mQ : Mem 64}
    {cont : BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (hE : E.Valid) (hinvQ : KittenInv E.cap P stQ) (hmvQ : stQ.max_v = E.mv32)
    (hshQ : stQ.ShapesOk E) (hcaQ : stQ.acap.toNat = E.acap)
    (hnant_le : stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat ≤ E.acap)
    (hretQ : KittenAnalyzePost E P ks stQ false)
    (hmQ : K2AnaBox E kPtr stQ R mQ)
    (hQ : ∀ ok ks' m', KittenAnalyzePost E P ks ks' ok →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (ok, ()) m')
    (hcont : stQ.nc.toNat < E.maxCl →
      stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat + stQ.nkl.toNat ≤ E.acap →
      (stQ.alen + (stQ.hdrTail[3]?.getD 0#32)).toNat =
        stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat →
      wp Γ Q X (cont (stQ.hdrTail[3]?.getD 0#32) stQ.nc
        (stQ.alen + (stQ.hdrTail[3]?.getD 0#32))) mQ) :
    wp Γ Q X (k2aLearnGuardSub kPtr E.mc32 stQ.nkl cont) mQ := by
  have hclQ := kittenInv_clauses_at hE hinvQ hmvQ
  have hkhQ : (kittenHdrWords stQ).length = 32 := kittenHdrWords_length hshQ.hdrTail_len
  have hmc32 : E.mc32.toNat = E.maxCl := kittenSub_mc32_toNat hE
  have hbc := k2a_learn_bounds_check hE hcaQ hclQ.nkl_le hnant_le
  dsimp only [k2aLearnGuardSub]
  refine ka_wp_ld32_s (ka_ld_hdr (i := 28) (by rw [hkhQ]; decide) hmQ) (by decide) ?_
  rw [k2a_hdr28_eq stQ hshQ.hdrTail_len]
  refine ka_wp_ld32 (ka_ld_hdr (i := 1) (ka_hdr_lt25 stQ (by decide)) hmQ) rfl <|
    ka_wp_ld32 (ka_ld_hdr (i := 13) (ka_hdr_lt25 stQ (by decide)) hmQ) rfl <|
    ka_wp_ld32 (ka_ld_hdr (i := 14) (ka_hdr_lt25 stQ (by decide)) hmQ) rfl <|
    ka_jnz_uge
      (fun _ => head_wp_ret rfl <| hQ false stQ mQ hretQ (k2Analyze_to_kittenMem hmQ))
      (fun hnc_lt' => head_wp_add rfl rfl <| head_wp_add rfl rfl <|
        ka_jnz_ugt
          (fun _ => head_wp_ret rfl <| hQ false stQ mQ hretQ (k2Analyze_to_kittenMem hmQ))
          (fun hfit_le => head_wp_add rfl rfl <|
            hcont (hmc32 ▸ hnc_lt') (hcaQ ▸ hbc.2.1 ▸ hfit_le) hbc.1))

private theorem k2a_post_mtf_learn {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stSw stQ : KittenState} {uip jlvl : BitVec 32}
    {R : Mem 64 → Prop} {mQ : Mem 64}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hBt : Γ.Has "kitten_backtrack" kittenBacktrackSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid) (hinvQ : KittenInv E.cap P stQ) (hmvQ : stQ.max_v = E.mv32)
    (hshQ : stQ.ShapesOk E) (hsyncQ : KittenTrailSynced stQ) (htlQ : kittenTailEq E.cap ks stQ)
    (hent_klQ : kittenSemEntails P ((stQ.kl.take stQ.nkl.toNat).map BitVec.toNat))
    (hcaQ : stQ.acap.toNat = E.acap) (hnkl_pos : 1 ≤ stQ.nkl.toNat)
    (hnant_le : stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat ≤ E.acap)
    (hant_ok : ∀ j < (stQ.hdrTail[3]?.getD 0#32).toNat,
      (stQ.arena[stQ.alen.toNat + j]?.getD 0#32).toNat < stQ.nc.toNat)
    (hkl_lt : ∀ k < stQ.nkl.toNat, (stQ.kl[k]?.getD 0#32).toNat < 2 * stQ.nv.toNat)
    (hkl_eq_Q : stQ.kl = stSw.kl) (hnkl_eq : stQ.nkl = stSw.nkl) (hsw0 : stSw.kl[0]? = some uip)
    (hsw_nt : ∀ k, 1 ≤ k → k < stSw.nkl.toNat →
      let l := (stSw.kl[k]?.getD 0#32).toNat
      l < 2 * stSw.nv.toNat ∧ (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
      stSw.vals[l]? = some 2#8)
    (hsw_nv : stSw.nv = ks.nv) (hsw_la : stSw.lvlArr = ks.lvlArr)
    (hvals_Q : stQ.vals = stSw.vals) (hj_lt : jlvl.toNat < ks.lvl.toNat)
    (huip_lt_k : uip.toNat < 2 * ks.nv.toNat)
    (huip_lvl_k : ks.lvlArr[uip.toNat / 2]?.getD 0#32 = ks.lvl)
    (hpresSw : KittenAnaPreserved ks stSw) (hstQ_eq : K2AnaQSt stSw stQ)
    (hretQ : KittenAnalyzePost E P ks stQ false)
    (hmQ : K2AnaBox E kPtr stQ R mQ)
    (hQ : ∀ ok ks' m', KittenAnalyzePost E P ks ks' ok →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (k2aPostMtfLearnExpr E kPtr uip stQ.nkl jlvl) mQ := by
  have hev := kittenSub_effV_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hclQ := kittenInv_clauses_at hE hinvQ hmvQ
  have hnkl_le : stQ.nkl.toNat ≤ E.effV := hclQ.nkl_le
  dsimp only [k2aPostMtfLearnExpr]
  rw [k2aLearnGuardSub_eq]
  refine k2a_learn_guard_wp hE hinvQ hmvQ hshQ hcaQ hnant_le hretQ hmQ hQ
    fun hnc_lt hfit hbc1 => ?_
  let nant := stQ.hdrTail[3]?.getD 0#32
  let base := stQ.alen.toNat + nant.toNat
  refine wp_while_state1 (fun p : BitVec 32 × List (BitVec 32) => p.1)
    (fun p => stQ.nkl.toNat - p.1.toNat)
    (fun p m7 => p.1.toNat ≤ stQ.nkl.toNat ∧ p.2.length = E.acap ∧
      (∀ k < base, p.2[k]? = stQ.arena[k]?) ∧
      (∀ k < p.1.toNat, p.2[base + k]? = stQ.kl[k]?) ∧
      K2AnaBox E kPtr { stQ with arena := p.2 } R m7)
    (fun L7 hL7 => head_wp_jump rfl rfl <| hL7 (0#32, stQ.arena) mQ
      ⟨Nat.zero_le _, hshQ.arena_len, fun _ _ => rfl,
        fun _ hk => absurd hk (Nat.not_lt_zero _), hmQ⟩) ?_
  rintro L7 ⟨i7, ar7⟩ m7 ⟨hi7_le, har7_len, har7_old, har7_lits, hm7⟩ ih7
  rw [Blocks.get_here]
  dsimp only at hi7_le har7_len har7_old har7_lits hm7
  refine ka_jnz_ult (fun hi7_lt => ?_) (fun hi7_f => ?_)
  · have hi7_kl : i7.toNat < stQ.kl.length := hshQ.kl_len ▸ Nat.lt_of_lt_of_le hi7_lt hnkl_le
    have hbi_lt : base + i7.toNat < E.acap := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi7_lt _) hfit
    have hoff_i : (stQ.alen + nant + i7).toNat = base + i7.toNat := by
      rw [BitVec.toNat_add, hbc1,
        Nat.mod_eq_of_lt (Nat.lt_trans hbi_lt (Nat.lt_trans hac.2 (by decide)))]
    have hoff_ar : base + i7.toNat < ar7.length := har7_len ▸ hbi_lt
    have hi7_1 : (i7 + 1#32).toNat = i7.toNat + 1 :=
      ka_add1 (Nat.lt_of_lt_of_le hi7_lt hnkl_le) (Nat.lt_of_le_of_lt hev.2.1 (by decide))
    let ar7' := ar7.set (base + i7.toNat) (stQ.kl[i7.toNat]'hi7_kl)
    refine head_wp_add rfl rfl <|
      ka_wp_ptr32 hoff_i <|
      ka_wp_ld32 (ka_ld_kl (ks := { stQ with arena := ar7 }) hi7_kl hm7) rfl <|
      ka_wp_st (ka_st_arena (ks := { stQ with arena := ar7 }) (stQ.kl[i7.toNat]'hi7_kl) hoff_ar hm7)
        rfl fun m7' hm7' =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ?_
    have hstep := k2a_arena_copy_step_at har7_len hshQ.kl_len hi7_lt hnkl_le hfit hi7_1
      har7_old har7_lits
    rw [List.getElem?_eq_getElem hi7_kl, Option.getD_some] at hstep
    exact ih7 (i7 + 1#32, ar7') m7' (hi7_1 ▸ ka_sub_lt hi7_lt)
      ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2, hm7'⟩
  · have hi7_eq : i7.toNat = stQ.nkl.toNat := Nat.le_antisymm hi7_le hi7_f
    rw [hi7_eq] at har7_lits
    let st7 : KittenState := { stQ with arena := ar7 }
    let stAl : KittenState := { st7 with alen := (stQ.alen + nant) + stQ.nkl }
    let stOff : KittenState := { stAl with clOff := stQ.clOff.set stQ.nc.toNat (stQ.alen + nant) }
    have hco_len : stQ.nc.toNat < stAl.clOff.length := hshQ.clOff_len ▸ hnc_lt
    refine ka_wp_ptr32 (i := 13) rfl <| head_wp_add rfl rfl <|
      ka_wp_st (ka_st_hdr (i := 13) ((stQ.alen + nant) + stQ.nkl)
        (ka_hdr_lt25 st7 (by decide)) hm7 stAl rfl rfl) rfl fun mAl hmAl =>
      ka_wp_st32 (ka_st_clOff (ks := stAl) (stQ.alen + nant) hco_len hmAl) rfl rfl fun mOff hmOff =>
      wp_unroll_group fun Js hJs =>
      ka_jnz_ugt_i
        (fun hgt => head_wp_jump rfl rfl <| hJs (65535#32, ()) mOff <| by
          rw [Blocks.get_here]
          exact k2a_learn_ticks_bt hAddTicks hBt hWatch hAssign hE hinvQ hmvQ hshQ hsyncQ htlQ
            hnc_lt hnkl_pos hnant_le hant_ok hfit har7_len har7_old har7_lits hkl_lt hent_klQ
            (Nat.le_of_lt hgt) (by decide) hkl_eq_Q hnkl_eq hsw0 hsw_nt hsw_nv hsw_la hvals_Q
            hj_lt huip_lt_k huip_lvl_k hpresSw hstQ_eq hmOff hQ)
        (fun hle => head_wp_jump rfl rfl <| hJs (nant, ()) mOff <| by
          rw [Blocks.get_here]
          exact k2a_learn_ticks_bt hAddTicks hBt hWatch hAssign hE hinvQ hmvQ hshQ hsyncQ htlQ
            hnc_lt hnkl_pos hnant_le hant_ok hfit har7_len har7_old har7_lits hkl_lt hent_klQ
            (Nat.le_refl _) hle hkl_eq_Q hnkl_eq hsw0 hsw_nt hsw_nv hsw_la hvals_Q
            hj_lt huip_lt_k huip_lvl_k hpresSw hstQ_eq hmOff hQ)

private noncomputable def k2aPostSwapExpr (E : KittenSub) (kPtr : BitVec 64)
    (uip nana nkl jlvl : BitVec 32) : Expr Val Cont [.bool] :=
  k2aPostSwapSub kPtr E.mv32 E.mc32 (kPtr + BitVec.ofNat 64 (4 * E.oAna))
    (kPtr + BitVec.ofNat 64 (4 * E.oKl)) (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) (kPtr + BitVec.ofNat 64 (4 * E.oArena))
    uip nana nkl jlvl

private theorem k2a_post_swap {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stF stSw : KittenState} {uip jlvl : BitVec 32}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hBt : Γ.Has "kitten_backtrack" kittenBacktrackSpec)
    (hMtf : Γ.Has "kitten_move_to_front" kittenMoveToFrontSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid) (hmv : ks.max_v = E.mv32)
    (huip_lt_k : uip.toNat < 2 * ks.nv.toNat)
    (huip_lvl_k : ks.lvlArr[uip.toNat / 2]?.getD 0#32 = ks.lvl)
    (hent_uip : kittenSemEntails P
      (uip.toNat :: ((stF.kl.take stF.nkl.toNat).drop 1).map BitVec.toNat))
    (hnkl_pos : 1 ≤ stF.nkl.toNat)
    (hj_lt : jlvl.toNat < ks.lvl.toNat)
    (hinvSw : KittenInv E.cap P stSw) (hsyncSw : KittenTrailSynced stSw)
    (hpresSw : KittenAnaPreserved ks stSw) (htlSw : kittenTailEq E.cap ks stSw)
    (hsw_nkl : stSw.nkl = stF.nkl) (hsw_nana : stSw.nana = stF.nana)
    (_hsw_ana : stSw.ana = stF.ana) (hsw0 : stSw.kl[0]? = some uip)
    (hsw_mem : ∀ x ∈ uip.toNat :: ((stF.kl.take stF.nkl.toNat).drop 1).map BitVec.toNat,
      x ∈ (stSw.kl.take stSw.nkl.toNat).map BitVec.toNat)
    (hsw_nt : ∀ k, 1 ≤ k → k < stSw.nkl.toNat →
      let l := (stSw.kl[k]?.getD 0#32).toNat
      l < 2 * stSw.nv.toNat ∧ (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
      stSw.vals[l]? = some 2#8)
    (hnant_le : stSw.alen.toNat + (stSw.hdrTail[3]?.getD 0#32).toNat ≤ E.acap)
    (hant_ok : ∀ j < (stSw.hdrTail[3]?.getD 0#32).toNat,
      (stSw.arena[stSw.alen.toNat + j]?.getD 0#32).toNat < stSw.nc.toNat)
    (hm4 : K2AnaBox E kPtr stSw R m4)
    (hQ : ∀ ok ks' m', KittenAnalyzePost E P ks ks' ok →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (k2aPostSwapExpr E kPtr uip stF.nana stF.nkl jlvl) m4 := by
  have hev := kittenSub_effV_bounds hE
  have hmvSw : stSw.max_v = E.mv32 := hpresSw.max_v.trans hmv
  have hshSw := kittenInv_shapes_at hE hinvSw hmvSw
  have hclSw := kittenInv_clauses_at hE hinvSw hmvSw
  have hna_le : stF.nana.toNat ≤ E.effV := hsw_nana ▸ hclSw.nana_le
  dsimp only [k2aPostSwapExpr, k2aPostSwapSub]
  refine wp_while_state1 (fun p : BitVec 32 × KittenState => p.1)
    (fun p => stF.nana.toNat - p.1.toNat)
    (fun p mQ => p.1.toNat ≤ stF.nana.toNat ∧ p.2.ShapesOk E ∧ K2AnaQSt stSw p.2 ∧
      (kittenMem E kPtr p.2 ⋆ R) mQ)
    (fun LM hLM => head_wp_jump rfl rfl <| hLM (0#32, stSw) m4
      ⟨Nat.zero_le _, hshSw, ⟨_, _, _, _, _, _, _, rfl⟩, k2Analyze_to_kittenMem hm4⟩) ?_
  rintro LM ⟨ai, stQ⟩ mQ ⟨hai_le, hshQ, hstQ_eq, hmQ⟩ ihQ
  rw [Blocks.get_here]
  dsimp only at hai_le hshQ hstQ_eq hmQ
  refine ka_jnz_ult (fun hai_lt => ?_) (fun _ => ?_)
  · have hai_an : ai.toNat < stQ.ana.length := hshQ.ana_len ▸ Nat.lt_of_lt_of_le hai_lt hna_le
    have hai1 : (ai + 1#32).toNat = ai.toNat + 1 :=
      ka_add1 (Nat.lt_of_lt_of_le hai_lt hna_le) (Nat.lt_of_le_of_lt hev.2.1 (by decide))
    have hmQA : K2AnaBox E kPtr stQ R mQ := kittenMem_to_k2Analyze hmQ
    obtain ⟨qf, ql, qs, qst, qp, qn, qsa, hstQ⟩ := hstQ_eq
    have hmvQ : stQ.max_v = E.mv32 := hstQ ▸ hmvSw
    have hnvQ : stQ.nv.toNat ≤ E.effV := hstQ ▸ hclSw.nv_le
    refine ka_wp_ld32 (ka_ld_ana hai_an hmQA) rfl <|
      wp_call_of_spec _ _
        (hMtf (kPtr, stQ.ana[ai.toNat]'hai_an, ()) mQ _ _
          ⟨E, stQ, R, hE, hshQ, hmvQ, hnvQ, hmQ, ?_⟩)
    intro qf' ql' qs' qst' qp' qn' qsa' mQ' stQ' hshQ' hmQ'
    exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ihQ (ai + 1#32, stQ') mQ' (hai1 ▸ ka_sub_lt hai_lt)
        ⟨hai1 ▸ hai_lt, hshQ',
          ⟨qf', ql', qs', qst', qp', qn', qsa', by dsimp only [stQ']; rw [hstQ]⟩, hmQ'⟩
  · obtain ⟨hinvQ, hsyncQ, htlQ, hent_klQ, hcaQ, _⟩ :=
      k2a_mtf_pre_learn_inv hE hinvSw hmvSw hsyncSw htlSw hsw_mem hent_uip hshQ hstQ_eq
    obtain ⟨qf, ql, qs, qst, qp, qn, qsa, hstQ⟩ := hstQ_eq
    have hmvQ : stQ.max_v = E.mv32 := hstQ ▸ hmvSw
    have hnklQ : stQ.nkl = stF.nkl := by rw [hstQ, hsw_nkl]
    have hkl_eq_Q : stQ.kl = stSw.kl := by rw [hstQ]
    have hnkl_eq : stQ.nkl = stSw.nkl := by rw [hstQ]
    have hvals_Q : stQ.vals = stSw.vals := by rw [hstQ]
    have hnant_le_Q : stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat ≤ E.acap := by
      rw [hstQ]; exact hnant_le
    have hant_ok_Q : ∀ j < (stQ.hdrTail[3]?.getD 0#32).toNat,
        (stQ.arena[stQ.alen.toNat + j]?.getD 0#32).toNat < stQ.nc.toNat := by
      rw [hstQ]; exact hant_ok
    have hkl_lt : ∀ k < stQ.nkl.toNat, (stQ.kl[k]?.getD 0#32).toNat < 2 * stQ.nv.toNat := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        have hk0' : (stQ.kl[0]?.getD 0#32).toNat = uip.toNat := by rw [hkl_eq_Q, hsw0]; rfl
        rw [hk0', show stQ.nv = ks.nv by rw [hstQ]; exact hpresSw.nv]
        exact huip_lt_k
      · rw [hkl_eq_Q, show stQ.nv = stSw.nv by rw [hstQ]]
        exact (hsw_nt k (Nat.pos_of_ne_zero hk0) (hnkl_eq ▸ hk)).1
    have hretQ := k2a_ret_q_post hinvQ hsyncQ htlQ hpresSw ⟨qf, ql, qs, qst, qp, qn, qsa, hstQ⟩
    rw [← hnklQ]
    exact k2a_post_mtf_learn hAddTicks hBt hWatch hAssign hE hinvQ hmvQ hshQ hsyncQ htlQ
      hent_klQ hcaQ (hnklQ ▸ hnkl_pos) hnant_le_Q hant_ok_Q hkl_lt hkl_eq_Q hnkl_eq hsw0
      hsw_nt hpresSw.nv hpresSw.lvlArr hvals_Q hj_lt huip_lt_k huip_lvl_k hpresSw
      ⟨qf, ql, qs, qst, qp, qn, qsa, hstQ⟩ hretQ (kittenMem_to_k2Analyze hmQ) hQ

/-! ## 5. Main `Func.wp` Theorem for `kitten_analyze` -/

private theorem k2a_prologue_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : BitVec 32 → BitVec 32 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [.bool]}
    (hE : E.Valid) (hsh : ks.ShapesOk E) (hmv : ks.max_v = E.mv32) (hmc : ks.max_cl = E.mc32)
    (hmA : K2AnaBox E kPtr ks R m)
    (hcont : ∀ m0,
      K2AnaBox E kPtr { ks with
        nkl := 1#32, nana := 0#32, openCnt := 0#32, hdrTail := ks.hdrTail.set 3 0#32 } R m0 →
      wp Γ Q X (cont E.mv32 E.mc32
        (kPtr + BitVec.ofNat 64 (4 * E.oLvl))
        (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
        (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
        (kPtr + BitVec.ofNat 64 (4 * E.oFlags))
        (kPtr + BitVec.ofNat 64 (4 * E.oAna))
        (kPtr + BitVec.ofNat 64 (4 * E.oKl))
        (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
        (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
        (kPtr + BitVec.ofNat 64 (4 * E.oArena))) m0) :
    wp Γ Q X (k2aPrologueSub kPtr cont) m := by
  have h21 : (kittenHdrWords ks)[21]'(ka_hdr_lt25 ks (by decide)) = E.mv32 := hmv
  have h23 : (kittenHdrWords ks)[23]'(ka_hdr_lt25 ks (by decide)) = E.mc32 := hmc
  let ks1 : KittenState := { ks with nkl := 1#32 }
  let ks2 : KittenState := { ks1 with nana := 0#32 }
  let ks3 : KittenState := { ks2 with openCnt := 0#32 }
  let ks4 : KittenState := { ks3 with hdrTail := ks.hdrTail.set 3 0#32 }
  have hst4_eq : (kittenHdrWords ks3).set 28 0#32 = kittenHdrWords ks4 := by cases ks; rfl
  dsimp only [k2aPrologueSub]
  refine ka_wp_ld32 (ka_ld_hdr (i := 21) (ka_hdr_lt25 ks (by decide)) hmA) rfl <|
    ka_wp_ld32 (ka_ld_hdr (i := 23) (ka_hdr_lt25 ks (by decide)) hmA) rfl <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_lshr_imm (c := 1) rfl rfl <|
    head_wp_add rfl rfl <| head_wp_shl_imm (c := 2) rfl rfl <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <|
    ka_wp_st32 (ka_st_hdr (i := 16) 1#32 (ka_hdr_lt25 ks (by decide)) hmA ks1 rfl rfl) rfl rfl
      fun m1 hm1 =>
    ka_wp_st32 (ka_st_hdr (i := 17) 0#32 (ka_hdr_lt25 ks1 (by decide)) hm1 ks2 rfl rfl) rfl rfl
      fun m2 hm2 =>
    ka_wp_st32 (ka_st_hdr (i := 20) 0#32 (ka_hdr_lt25 ks2 (by decide)) hm2 ks3 rfl rfl) rfl rfl
      fun m3 hm3 =>
    ka_wp_st32_s (ka_st_hdr (i := 28) 0#32
      (by rw [kittenHdrWords_length (ks := ks3) hsh.hdrTail_len]; decide)
      hm3 ks4 hst4_eq rfl) (by decide) rfl fun m4 hm4 => ?_
  dsimp only [Arg.val, Prod.fst]
  rw [h21, h23, k1_ptr_lvl (E := E) kPtr, k1_ptr_rsn kPtr hE, k1_ptr_trl kPtr hE,
    k1_ptr_flags kPtr hE, k1_ptr_ana kPtr hE, k1_ptr_kl kPtr hE, k2a_ptr_cloff kPtr hE,
    k1_ptr_clsz_step kPtr hE, k1_ptr_arena_step kPtr hE]
  exact hcont m4 hm4

private theorem k2a_main_outer_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks ks1 : KittenState} {R : Mem 64 → Prop} {m1 : Mem 64}
    {contJlvl : BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (hAnaCl : Γ.Has "kitten_analyze_clause" kittenAnalyzeClauseSpec)
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (hnv : ks.nv.toNat ≤ E.effV)
    (hinv1 : KittenAnaInv E P ks1 ks.trl_end.toNat)
    (hpres_k1 : KittenAnaPreserved ks ks1) (htl_k1 : kittenTailEq E.cap ks ks1)
    (hent1 : kittenSemEntails P (kittenResolventLits ks1 ks.trl_end.toNat))
    (hm1A : K2AnaBox E kPtr ks1 R m1)
    (hQ : ∀ ok ks' m', KittenAnalyzePost E P ks ks' ok →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (ok, ()) m')
    (hcont : ∀ (uip : BitVec 32) (stB stF : KittenState) (mf : Mem 64),
      K2AnaBrkPost E P ks uip stB →
      stF.nana = stB.nana ∧ stF.nkl = stB.nkl ∧ stF.kl = stB.kl ∧ stF.ana = stB.ana ∧
        stF.alen = stB.alen ∧ stF.hdrTail = stB.hdrTail ∧ stF.arena = stB.arena →
      uip ≠ 0xFFFFFFFF#32 →
      KittenInv E.cap P stF → KittenTrailSynced stF →
      KittenAnaPreserved ks stF → kittenTailEq E.cap ks stF →
      K2AnaBox E kPtr stF R mf →
      wp Γ Q X (contJlvl uip stF.nana) mf) :
    wp Γ Q X (k2aMainOuterSub kPtr
      (kPtr + BitVec.ofNat 64 (4 * E.oLvl))
      (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
      (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
      (kPtr + BitVec.ofNat 64 (4 * E.oFlags))
      (kPtr + BitVec.ofNat 64 (4 * E.oAna))
      contJlvl) m1 := by
  have hev := kittenSub_effV_bounds hE
  dsimp only [k2aMainOuterSub]
  refine ka_wp_ld32 (ka_ld_hdr (i := 2) (ka_hdr_lt25 ks1 (by decide)) hm1A) rfl <|
    ka_wp_ld32 (ka_ld_hdr (i := 4) (ka_hdr_lt25 ks1 (by decide)) hm1A) rfl ?_
  refine wp_while_break_state
    (brkTs := [i32, i32]) (lpTs := [i32]) (β := BitVec 32 × BitVec 32 × KittenState)
    (fun b => (b.1, b.2.1, ()))
    (fun b mb => K2AnaBrkPost E P ks b.2.1 b.2.2 ∧ K2AnaBox E kPtr b.2.2 R mb)
    (α := BitVec 32 × KittenState) (fun p => (p.1, ())) (fun p => p.1.toNat)
    (fun p ml => KittenAnaInv E P p.2 p.1.toNat ∧ KittenAnaPreserved ks p.2 ∧
      kittenTailEq E.cap ks p.2 ∧ kittenSemEntails P (kittenResolventLits p.2 p.1.toNat) ∧
      K2AnaBox E kPtr p.2 R ml) ?_ ?_ ?_
  · rintro B ⟨_, uip, stB⟩ mB ⟨hBrk, hmB⟩
    rw [Blocks.get_here]
    dsimp only at hBrk hmB
    clear hm1A hinv1 hent1 hAnaCl
    have hnvB : stB.nv = ks.nv := hBrk.pres.nv
    have hna_mv : stB.nana.toNat ≤ E.effV := Nat.le_trans (hnvB ▸ hBrk.nana_le) hnv
    have hnk_mv : stB.nkl.toNat ≤ E.effV := Nat.le_trans (hnvB ▸ hBrk.nkl_le) hnv
    refine ka_wp_ld32 (ka_ld_hdr (i := 17) (ka_hdr_lt25 stB (by decide)) hmB) rfl ?_
    refine wp_while_state1 (fun p : BitVec 32 × List (BitVec 32) => p.1)
      (fun p => stB.nana.toNat - p.1.toNat)
      (fun p mf => p.1.toNat ≤ stB.nana.toNat ∧ p.2.length = E.effV ∧
        (∀ v < stB.nv.toNat,
          (∃ j < p.1.toNat, (stB.ana[j]?.getD 0#32).toNat = v) →
          (p.2[v]?.getD 0#32 &&& 2#32) = 0#32) ∧
        (∀ v < stB.nv.toNat, (stB.flags[v]?.getD 0#32 &&& 2#32) = 0#32 →
          (p.2[v]?.getD 0#32 &&& 2#32) = 0#32) ∧
        (∀ v, stB.nv.toNat ≤ v → v < E.effV → p.2[v]? = stB.flags[v]?) ∧
        K2AnaBox E kPtr { stB with flags := p.2 } R mf)
      (fun Lf hLf => head_wp_jump rfl rfl <| hLf (0#32, stB.flags) mB ⟨Nat.zero_le _,
        hBrk.sh.flags_len, fun _ _ ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _),
        fun _ _ h => h, fun _ _ _ => rfl, hmB⟩) ?_
    rintro Lf ⟨ai, fls⟩ mf ⟨hai_le, hfls_len, hcl_done, hcl_orig, htl_fl, hmf⟩ ihf
    rw [Blocks.get_here]
    dsimp only at hai_le hfls_len hcl_done hcl_orig htl_fl hmf
    refine ka_jnz_ult (fun hai_lt => ?_) (fun hai_f => ?_)
    · have hai_an : ai.toNat < stB.ana.length := hBrk.sh.ana_len ▸ Nat.lt_of_lt_of_le hai_lt hna_mv
      have hav_lt : (stB.ana[ai.toNat]?.getD 0#32).toNat < stB.nv.toNat :=
        hBrk.ana_lt ai.toNat hai_lt
      have hav_fl : (stB.ana[ai.toNat]'hai_an).toNat < fls.length := by
        rw [hfls_len]
        have h1 := hav_lt
        rw [List.getElem?_eq_getElem hai_an, Option.getD_some, hnvB] at h1
        exact Nat.lt_of_lt_of_le h1 hnv
      have hai1 : (ai + 1#32).toNat = ai.toNat + 1 :=
        ka_add1 (Nat.lt_of_lt_of_le hai_lt hna_mv) (Nat.lt_of_le_of_lt hev.2.1 (by decide))
      let fls' := fls.set (stB.ana[ai.toNat]'hai_an).toNat
        (fls[(stB.ana[ai.toNat]'hai_an).toNat]'hav_fl &&& ~~~2#32)
      refine ka_wp_ld32 (ka_ld_ana (ks := { stB with flags := fls }) hai_an hmf) rfl <|
        ka_wp_ptr32 rfl <|
        ka_wp_ld32 (ka_ld_flags (ks := { stB with flags := fls }) hav_fl hmf) rfl <|
        head_wp_not_bits rfl <| head_wp_and rfl rfl <|
        ka_wp_st (ka_st_flags (ks := { stB with flags := fls })
          (fls[(stB.ana[ai.toNat]'hai_an).toNat]'hav_fl &&& ~~~2#32) hav_fl hmf) rfl
          fun mf' hmf' =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ?_
      have hcf := k2a_clear_flags_step_inv hfls_len (hnvB ▸ hnv) hai_lt hav_lt hai1
        hcl_done hcl_orig htl_fl
      dsimp only at hcf
      rw [List.getElem?_eq_getElem hai_an, Option.getD_some,
        List.getElem?_eq_getElem hav_fl, Option.getD_some] at hcf
      exact ihf (ai + 1#32, fls') mf' (hai1 ▸ ka_sub_lt hai_lt)
        ⟨hcf.1, hcf.2.1, hcf.2.2.1, hcf.2.2.2.1, hcf.2.2.2.2, hmf'⟩
    · have hai_eq : ai.toNat = stB.nana.toNat := Nat.le_antisymm hai_le hai_f
      obtain ⟨hinvF, hsyncF, hpresF, htlF⟩ := k2a_clear_flags_exit hE hinv hmv hsync hBrk
        hfls_len hna_mv hnk_mv (hai_eq ▸ hcl_done) hcl_orig htl_fl
      let stF : KittenState := { stB with flags := fls }
      exact ka_jnz_eq_i
        (fun _ => head_wp_ret rfl <| hQ false stF mf ⟨hinvF, hsyncF, hpresF.nv, htlF,
          hpresF.nassump, hpresF.assump, hpresF.incons, hpresF.status, hpresF.neq,
          fun h => by cases h⟩ (k2Analyze_to_kittenMem hmf))
        (fun huip_ne => hcont uip stB stF mf hBrk ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          huip_ne hinvF hsyncF hpresF htlF hmf)
  · rintro B L' ⟨idx_bv, st⟩ mL hB hL ⟨hinvL, hpresL, htlL, hentL, hmL⟩
    rw [Blocks.get_here]
    exact k2a_uip_loop_step hAnaCl hE hpres_k1.lvl hinvL hpresL htlL hentL hmL hB hL
  · intro B L' _hB hL
    exact wp_jump_state (proj := fun p : BitVec 32 × KittenState => (p.1, ()))
      (ks1.trl_end, ks1) rfl (hL (ks1.trl_end, ks1) m1
        ⟨by rw [hpres_k1.trl_end]; exact hinv1, hpres_k1, htl_k1,
         by rw [hpres_k1.trl_end]; exact hent1, hm1A⟩)

/-- WP proof for `kitten_analyze`. -/
public theorem kitten_analyze_wp (Γ : Env)
    (hAnaCl : Γ.Has "kitten_analyze_clause" kittenAnalyzeClauseSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hBt : Γ.Has "kitten_backtrack" kittenBacktrackSpec)
    (hMtf : Γ.Has "kitten_move_to_front" kittenMoveToFrontSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec) :
    ∀ args m Q X, kittenAnalyzeSpec args m Q X →
      Func.wp Γ kitten_analyze_body args m Q X := by
  rintro ⟨kPtr, confl_cid, ⟨⟩⟩ m Q X
    ⟨E, P, ks, R, ⟨hE, hinv, hmv, hsync, hlvl_pos, hlvl_wit, hconfl_lt, hconfl_fals⟩, hm, hQ⟩
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnv := hcl.nv_le
  have hmc : ks.max_cl = E.mc32 := hcl.max_cl_eq
  have htrl_len : ks.trl_end.toNat ≤ ks.trl.length :=
    hsh.trl_len ▸ Nat.le_trans hinv.assign.trl_end_le hnv
  have hvdec : ∃ v < ks.nv.toNat, ks.lvlArr[v]?.getD 0#32 = ks.lvl := by
    obtain ⟨i0, hi0, hl0⟩ := hlvl_wit
    have hlt := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hi0 htrl_len)
    exact ⟨(ks.trl[i0]?.getD 0#32).toNat / 2, Nat.div_lt_of_lt_mul hlt, hl0⟩
  dsimp only [Func.wp]
  rw [k2aPrologueSub_eq]
  have hmA : K2AnaBox E kPtr ks R m := kittenMem_to_k2Analyze hm
  clear hm
  refine k2a_prologue_wp hE hsh hmv hmc hmA fun m0 hm0 => ?_
  dsimp only
  let ks0 : KittenState :=
    { ks with nkl := 1#32, nana := 0#32, openCnt := 0#32, hdrTail := ks.hdrTail.set 3 0#32 }
  obtain ⟨hinv0, hpres0, htl0⟩ := k2a_init_anaInv hE hinv hmv hsync hlvl_pos hvdec
  have hm0' : (kittenMem E kPtr ks0 ⋆ R) m0 := k2Analyze_to_kittenMem hm0
  refine wp_call_of_spec _ _
    (hAnaCl (kPtr, confl_cid, 0xFFFFFFFF#32, ()) _ _ _
      ⟨E, P, ks0, ks.trl_end.toNat, R,
        ⟨hE, hinv0, hconfl_lt, hvdec,
          by simpa only [ks0, kittenClauseLits, kittenClauseOff, kittenClauseSize] using
            k2a_init_clause_res hinv hsync hconfl_lt hconfl_fals,
          fun h => absurd rfl h⟩,
        hm0', ?_⟩)
  rintro ks1 m1 ⟨hinv1, hpres1, htl1, hent1, _⟩ hm1
  have hpres_k1 := kittenAnaPreserved_trans hpres0 hpres1
  have htl_k1 := kittenTailEq_trans htl0 htl1
  have hm1A : K2AnaBox E kPtr ks1 R m1 := kittenMem_to_k2Analyze hm1
  clear hm1 hm0 hm0' hmA
  refine wp_congr_expr
    (e₂ := k2aMainOuterSub kPtr
      (kPtr + BitVec.ofNat 64 (4 * E.oLvl))
      (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
      (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
      (kPtr + BitVec.ofNat 64 (4 * E.oFlags))
      (kPtr + BitVec.ofNat 64 (4 * E.oAna))
      fun uip nana => k2aJlvlSwapExpr E kPtr uip fun nkl jlvl =>
        k2aPostSwapExpr E kPtr uip nana nkl jlvl)
    (by dsimp only [k2aMainOuterSub, k2aJlvlSwapExpr, k2aJlvlSwapSub, k2aPostSwapExpr,
      k2aPostSwapSub]) ?_
  refine k2a_main_outer_wp hAnaCl hE hinv hmv hsync hnv hinv1 hpres_k1 htl_k1 hent1 hm1A hQ
    fun uip stB stF mf hBrk hfeq huip_ne hinvF hsyncF hpresF htlF hmf => ?_
  have hnvB : stB.nv = ks.nv := hBrk.pres.nv
  obtain ⟨huip_lt, huip_lvl, hkl_ntB, hent_uip⟩ := hBrk.uip_ok huip_ne
  have huip_lt_k : uip.toNat < 2 * ks.nv.toNat := by rw [← hnvB]; exact huip_lt
  have huip_lvl_k : ks.lvlArr[uip.toNat / 2]?.getD 0#32 = ks.lvl := by
    rw [← hBrk.pres.lvlArr, ← hBrk.pres.lvl]; exact huip_lvl
  have hnkl_posF : 1 ≤ stF.nkl.toNat := by rw [hfeq.2.1]; exact hBrk.nkl_pos
  have hnkl_leF : stF.nkl.toNat ≤ stF.nv.toNat := by
    rw [hfeq.2.1, hpresF.nv, ← hnvB]; exact hBrk.nkl_le
  have hkl_ntF : ∀ k, 1 ≤ k → k < stF.nkl.toNat →
      let l := (stF.kl[k]?.getD 0#32).toNat
      l < 2 * stF.nv.toNat ∧ (stF.lvlArr[l / 2]?.getD 0#32).toNat < stF.lvl.toNat ∧
      stF.vals[l]? = some 2#8 := by
    intro k hk1 hk2
    rw [hfeq.2.1] at hk2
    have h := hkl_ntB k hk1 hk2
    dsimp only at h ⊢
    rw [hfeq.2.2.1, hpresF.nv, ← hnvB, hpresF.lvlArr, ← hBrk.pres.lvlArr,
      hpresF.lvl, ← hBrk.pres.lvl, hpresF.vals, ← hBrk.pres.vals]
    exact h
  refine k2a_jlvl_swap
    (cont := fun nkl jlvl => k2aPostSwapExpr E kPtr uip stF.nana nkl jlvl)
    hE hmv hlvl_pos hinvF hsyncF hpresF htlF hnkl_posF hnkl_leF hkl_ntF hmf ?_
  intro jlvl stSw m4 hj_lt _hj0_1 hinvSw hsyncSw hpresSw htlSw
    hsw_nkl hsw_nana hsw_ana hsw_al hsw_ht hsw_ar hsw0 hsw_mem hsw_nt hm4
  have hnant_sw : stSw.alen.toNat + (stSw.hdrTail[3]?.getD 0#32).toNat ≤ E.acap := by
    rw [hsw_al, hfeq.2.2.2.2.1, hsw_ht, hfeq.2.2.2.2.2.1]; exact hBrk.nant_le
  have hant_sw : ∀ j < (stSw.hdrTail[3]?.getD 0#32).toNat,
      (stSw.arena[stSw.alen.toNat + j]?.getD 0#32).toNat < stSw.nc.toNat := by
    rw [hsw_al, hfeq.2.2.2.2.1, hsw_ht, hfeq.2.2.2.2.2.1, hsw_ar, hfeq.2.2.2.2.2.2,
      hpresSw.nc, ← hBrk.pres.nc]
    exact hBrk.ant_ok
  exact k2a_post_swap hAddTicks hBt hMtf hWatch hAssign hE hmv huip_lt_k
    huip_lvl_k (by rw [hfeq.2.2.1, hfeq.2.1]; exact hent_uip)
    hnkl_posF hj_lt hinvSw hsyncSw hpresSw htlSw
    hsw_nkl hsw_nana hsw_ana hsw0 hsw_mem hsw_nt hnant_sw hant_sw hm4 hQ

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
