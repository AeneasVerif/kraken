/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_save_core_to_top
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Analyze
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2FailCid
import LeanQbe.T.Logic.ControlComb
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Helpers & Sub-Loop WP Proofs for `kitten_save_core_to_top` (`Proofs.Kitten.K2SaveCore`)

Bitwise, memory, invariant, acyclic weight, unmark-loop, and antecedent-loop WP helpers
split from `kitten_save_core_to_top.lean` under canonical `framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Internal.Sat Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Src.Kitten

/-! ## 1. Bitwise, Memory, Invariant Preservation, and Acyclic Weight Helpers -/

private theorem ksc_or_core_and_not (x : BitVec 32) (h : (x &&& 0x8000#32) = 0#32) :
    ((x ||| 0x8000#32) &&& ~~~0x8000#32) = x := by
  ext i
  have hi := congrArg (·[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at hi ⊢
  revert hi; generalize x[i] = a; generalize (0x8000#32 : BitVec 32)[i] = b
  cases a <;> cases b <;> decide

private theorem ksc_and_not_core (x : BitVec 32) (h : (x &&& 0x8000#32) = 0#32) :
    (x &&& ~~~0x8000#32) = x := by
  ext i
  have hi := congrArg (·[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hi ⊢
  revert hi; generalize x[i] = a; generalize (0x8000#32 : BitVec 32)[i] = b
  cases a <;> cases b <;> decide

public theorem ksc_or_core_nz (x : BitVec 32) :
    ((x ||| 0x8000#32) &&& 0x8000#32) ≠ 0#32 := by
  intro h; have hi := congrArg (·[15]) h; simp at hi

private theorem ksc_clauseLits_eq_of_arena_eq {ks : KittenState} {ar : List (BitVec 32)}
    {cid : Nat} (har_len : ar.length = ks.arena.length)
    (hoff : kittenClauseOff ks cid + kittenClauseSize ks cid ≤ ks.alen.toNat)
    (har_old : ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) :
    kittenClauseLits { ks with arena := ar } cid = kittenClauseLits ks cid := by
  unfold kittenClauseLits kittenClauseOff kittenClauseSize
  dsimp only
  congr 1
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop, har_len]
  · intro i hi1 hi2
    simp only [List.length_take, List.length_drop] at hi1
    simp only [List.getElem_take, List.getElem_drop]
    have hlt : (ks.clOff[cid]?.getD 0#32).toNat + i < ks.alen.toNat := by
      unfold kittenClauseOff kittenClauseSize at hoff; omega
    have h1 : (ks.clOff[cid]?.getD 0#32).toNat + i < ar.length := by omega
    have h2 : (ks.clOff[cid]?.getD 0#32).toNat + i < ks.arena.length := by omega
    have heq := har_old _ hlt
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at heq
    exact heq

public theorem ksc_inv_of_arena_eq {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {ar : List (BitVec 32)} (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (har_len : ar.length = E.acap) (har_old : ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) :
    KittenInv E.cap P { ks with arena := ar } := by
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have har_len' : ar.length = ks.arena.length := by rw [har_len, hsh.arena_len]
  have hsub_eq : kittenSubOf E.cap ks.max_v.toNat = E := by
    rw [hmv, kittenSub_mv32_toNat hE]; exact kittenSubOf_eq hE
  have hcl_lits : ∀ cid < ks.nc.toNat,
      kittenClauseLits { ks with arena := ar } cid = kittenClauseLits ks cid := fun cid hc =>
    ksc_clauseLits_eq_of_arena_eq har_len' (hcl.cl_wf cid hc).1 har_old
  refine ⟨hinv.heff, ?_, ?_, ?_, { hinv.assign with }, ?_⟩
  · rw [hsub_eq]; exact { hsh with arena_len := har_len }
  · rw [hsub_eq]
    refine { hcl with cl_wf := fun cid hc => ?_ }
    have hwf := hcl.cl_wf cid hc
    refine ⟨hwf.1, ?_, ?_, hwf.2.2.2.1, ?_⟩
    · rw [hcl_lits cid hc]; exact hwf.2.1
    · rw [hcl_lits cid hc]; exact hwf.2.2.1
    · intro hlrn
      obtain ⟨h1, h2, h3⟩ := hwf.2.2.2.2 hlrn
      refine ⟨h1, h2, fun j hj => ?_⟩
      dsimp only at h1 hj ⊢
      have hj_al : kittenClauseOff ks cid - (ks.clSz[cid]?.getD 0#32 >>> 16).toNat + j <
          ks.alen.toNat := by have := hwf.1; omega
      change (ar[kittenClauseOff ks cid - (ks.clSz[cid]?.getD 0#32 >>> 16).toNat + j]?.getD
        0#32).toNat < cid
      rw [har_old _ hj_al]; exact h3 j hj
  · obtain ⟨chains, wslot, h1, h2, h3, h4, h5⟩ := hinv.watches
    refine ⟨chains, wslot, h1, h2, h3, h4, fun l hl w hw => ?_⟩
    obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ := h5 l hl w hw
    have hcid_lt : w / 2 < ks.nc.toNat := by omega
    have hwf := hcl.cl_wf (w / 2) hcid_lt
    have hsum := h3 (w / 2) hcid_lt
    have hsl : wslot w < 2 := by
      by_cases hpar : w % 2 = 0
      · have heq : w = 2 * (w / 2) := by omega
        rw [heq]; omega
      · have heq : w = 2 * (w / 2) + 1 := by omega
        rw [heq]; omega
    have hsl1 : (wslot w ^^^ 1) < 2 := by
      rcases k1_nat_xor1_cases (wslot w) with ⟨_, hx⟩ | ⟨_, hx⟩ <;> omega
    refine ⟨hw1, hw2, ?_, hw4, ?_, hw6, ?_⟩
    · change (ar[kittenClauseOff ks (w / 2) + wslot w]?.getD 0#32).toNat = l
      rw [har_old _ (by have := hwf.1; omega)]; exact hw3
    · rw [hcl_lits (w / 2) hcid_lt]; exact hw5
    · intro hsz2
      change _ = (ar[kittenClauseOff ks (w / 2) + (wslot w ^^^ 1)]?.getD 0#32).toNat
      rw [har_old _ (by have := hwf.1; omega)]; exact hw7 hsz2
  · intro i hi
    have hr := hinv.reasons i hi
    dsimp only at hr ⊢
    rcases hr with hff | ⟨hlt, hm, hres⟩
    · exact Or.inl hff
    · right; rw [hcl_lits _ hlt]; exact ⟨hlt, hm, hres⟩

@[expose] public def kscRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
  kittenAnalyzeRest E kPtr ks)))))

@[expose, reducible] public def KscMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (clSz ar : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) clSz ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆
  (kscRest E kPtr ks ⋆ R))))

public theorem kittenMem_eq_kscMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) :
    (kittenMem E kPtr ks ⋆ R) = KscMem E kPtr ks ks.clSz ks.arena R := by
  unfold KscMem kscRest
  rw [kittenMem_eq_analyze]
  sep_perm

public theorem kscMem_to_kittenMem {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {ar : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : KscMem E kPtr ks ks.clSz ar R m) :
    (kittenMem E kPtr { ks with arena := ar } ⋆ R) m := by
  rw [kittenMem_eq_analyze]
  fperm [KscMem, kscRest, kittenAnalyzeRest] hm

@[expose] public noncomputable def kscAntSum (ks : KittenState) {cid : Nat} (f : ∀ m, m < cid → Nat)
    (off nant : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let a := (ks.arena[off - nant + k]?.getD 0#32).toNat
    (if h : a < cid then f a h else 0) + kscAntSum ks f off nant k

@[expose] public noncomputable def kscWeight (ks : KittenState) : Nat → Nat :=
  WellFounded.fix Nat.lt_wfRel.wf fun cid rec =>
    let raw := ks.clSz[cid]?.getD 0#32
    if (raw &&& 0x4000#32) ≠ 0#32 then
      2 + kscAntSum ks rec (kittenClauseOff ks cid) (raw >>> 16).toNat (raw >>> 16).toNat
    else 2

public theorem kscWeight_eq (ks : KittenState) (cid : Nat) :
    kscWeight ks cid =
      let raw := ks.clSz[cid]?.getD 0#32
      if (raw &&& 0x4000#32) ≠ 0#32 then
        2 + @kscAntSum ks cid (fun m _ => kscWeight ks m)
          (kittenClauseOff ks cid) (raw >>> 16).toNat (raw >>> 16).toNat
      else 2 := by
  unfold kscWeight; rw [WellFounded.fix_eq]; rfl

public theorem kscWeight_ge_two (ks : KittenState) (cid : Nat) : 2 ≤ kscWeight ks cid := by
  rw [kscWeight_eq]; dsimp only
  split <;> omega

public theorem kscAntSum_eq_sum (ks : KittenState) {cid off nant : Nat}
    (f : ∀ m, m < cid → Nat) (g : Nat → Nat)
    (hfg : ∀ m (hm : m < cid), f m hm = g m)
    (k : Nat) (hlt : ∀ j < k, (ks.arena[off - nant + j]?.getD 0#32).toNat < cid) :
    kscAntSum ks f off nant k =
      (List.range k).foldl
        (fun acc j => acc + g (ks.arena[off - nant + j]?.getD 0#32).toNat) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [kscAntSum]
    have hk := hlt k (Nat.lt_succ_self k)
    simp only [hk, ↓reduceDIte]
    rw [hfg _ hk, ih (fun j hj => hlt j (by omega))]
    omega

@[expose] public noncomputable def kscAntRem (ks : KittenState) (off nant : Nat) (ai : Nat) : Nat :=
  ((List.range nant).drop ai).foldl
    (fun acc j => acc + kscWeight ks (ks.arena[off - nant + j]?.getD 0#32).toNat) 0

public theorem kscAntRem_zero (ks : KittenState) (off nant : Nat) :
    kscAntRem ks off nant 0 =
      (List.range nant).foldl
        (fun acc j => acc + kscWeight ks (ks.arena[off - nant + j]?.getD 0#32).toNat) 0 := rfl

private theorem kscAntRem_step (ks : KittenState) (off nant ai : Nat) (h : ai < nant) :
    kscAntRem ks off nant ai =
      kscWeight ks (ks.arena[off - nant + ai]?.getD 0#32).toNat +
        kscAntRem ks off nant (ai + 1) := by
  unfold kscAntRem
  have hdrop : (List.range nant).drop ai = ai :: (List.range nant).drop (ai + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; exact h)]
    simp
  rw [hdrop, List.foldl_cons, Nat.zero_add]
  generalize (List.range nant).drop (ai + 1) = xs
  have hgen : ∀ (xs : List Nat) (a : Nat),
      xs.foldl (fun acc j => acc + kscWeight ks (ks.arena[off - nant + j]?.getD 0#32).toNat) a =
        a + xs.foldl
          (fun acc j => acc + kscWeight ks (ks.arena[off - nant + j]?.getD 0#32).toNat) 0 := by
    intro xs; induction xs with
    | nil => intro a; simp
    | cons x tl ih =>
      intro a; simp only [List.foldl_cons, Nat.zero_add]; rw [ih, ih (kscWeight _ _)]; omega
  exact hgen xs _

@[expose] public noncomputable def kscStackWeight (ks : KittenState) (ar : List (BitVec 32))
    (alen : Nat) : Nat → Nat
  | 0 => 0
  | 1 =>
    let x := ar[alen]?.getD 0#32
    if x = 0xFFFFFFFF#32 then 1 else kscWeight ks x.toNat
  | k + 2 =>
    let top := ar[alen + k + 1]?.getD 0#32
    if top = 0xFFFFFFFF#32 then
      1 + kscStackWeight ks ar alen k
    else
      kscWeight ks top.toNat + kscStackWeight ks ar alen (k + 1)

public theorem kscStackWeight_congr {ks : KittenState} {ar1 ar2 : List (BitVec 32)}
    {alen len : Nat} (h : ∀ i < len, ar1[alen + i]? = ar2[alen + i]?) :
    kscStackWeight ks ar1 alen len = kscStackWeight ks ar2 alen len := by
  induction len using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 =>
      dsimp only [kscStackWeight]
      have h0 := h 0 (by omega); simp only [Nat.add_zero] at h0; rw [h0]
    | k + 2 =>
      dsimp only [kscStackWeight]
      have htop := h (k + 1) (by omega)
      have hidx : alen + (k + 1) = alen + k + 1 := by omega
      rw [hidx] at htop; rw [htop]
      by_cases hff : ar2[alen + k + 1]?.getD 0#32 = 0xFFFFFFFF#32
      · simp only [hff, ↓reduceIte]; rw [ih k (by omega) (fun i hi => h i (by omega))]
      · simp only [hff, ↓reduceIte]; rw [ih (k + 1) (by omega) (fun i hi => h i (by omega))]

private theorem kscStackWeight_push_cid {ks : KittenState} {ar : List (BitVec 32)}
    {alen len : Nat} {c : BitVec 32} (hlen : alen + len < ar.length) (hne : c ≠ 0xFFFFFFFF#32) :
    kscStackWeight ks (ar.set (alen + len) c) alen (len + 1) =
      kscWeight ks c.toNat + kscStackWeight ks ar alen len := by
  match len with
  | 0 =>
    dsimp only [kscStackWeight]
    simp only [Nat.add_zero] at hlen ⊢
    rw [List.getElem?_set_self hlen, Option.getD_some]
    simp only [hne, ↓reduceIte]
  | k + 1 =>
    dsimp only [kscStackWeight]
    have hidx : alen + k + 1 = alen + (k + 1) := by omega
    rw [hidx, List.getElem?_set_self hlen, Option.getD_some]
    simp only [hne, ↓reduceIte]
    congr 1
    exact kscStackWeight_congr fun i hi => List.getElem?_set_ne (by omega)

public theorem kscStackWeight_push_pair {ks : KittenState} {ar : List (BitVec 32)}
    {alen len : Nat} {c : BitVec 32} (_h1 : alen + len < ar.length)
    (h2 : alen + len + 1 < ar.length) :
    kscStackWeight ks ((ar.set (alen + len) c).set (alen + len + 1) 0xFFFFFFFF#32) alen (len + 2) =
      1 + kscStackWeight ks ar alen len := by
  dsimp only [kscStackWeight]
  rw [List.getElem?_set_self (by simp; exact h2), Option.getD_some]
  simp only [↓reduceIte]
  congr 1
  exact kscStackWeight_congr fun i hi => by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

/-! ## 2. Unmark Loop & Antecedent-Push Loop WP Lemmas -/

public structure KscDfsInv (E : KittenSub) (ks : KittenState) (top_end : BitVec 32)
    (core_cnt sp wr : BitVec 32) (clSz ar : List (BitVec 32)) : Prop where
  hclsz_len : clSz.length = E.maxCl
  har_len : ar.length = E.acap
  hwr_add : wr.toNat + core_cnt.toNat = top_end.toNat
  hal_le_sp : ks.alen.toNat ≤ sp.toNat
  hsp_le_wr : sp.toNat ≤ wr.toNat
  har_old : ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?
  har_above : ∀ i, top_end.toNat ≤ i → i < E.acap → ar[i]? = ks.arena[i]?
  hcore_ok : ∀ j < core_cnt.toNat, (ar[wr.toNat + j]?.getD 0#32).toNat < ks.nc.toNat
  hstk_ok : ∀ i, ks.alen.toNat ≤ i → i < sp.toNat →
    ar[i]?.getD 0#32 = 0xFFFFFFFF#32 ∨ (ar[i]?.getD 0#32).toNat < ks.nc.toNat
  hstk_pair : ∀ i, ks.alen.toNat ≤ i → i + 1 < sp.toNat →
    ar[i + 1]?.getD 0#32 = 0xFFFFFFFF#32 → (ar[i]?.getD 0#32).toNat < ks.nc.toNat
  hclsz_eq : ∀ c < E.maxCl,
    clSz[c]? = ks.clSz[c]? ∨
    (c < ks.nc.toNat ∧ clSz[c]? = some (ks.clSz[c]?.getD 0#32 ||| 0x8000#32) ∧
      ∃ j < core_cnt.toNat, (ar[wr.toNat + j]?.getD 0#32).toNat = c)

@[expose, reducible] public noncomputable def kscUnmarkLoopExpr (E : KittenSub) (kPtr : BitVec 64)
    (core_cnt wr : BitVec 32) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32]])
    (fun Js =>
      Blocks.cons
        (fun p_49 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var p_49.fst, Arg.var core_cnt, ()) } fun p_50 =>
          Expr.jnz (Arg.var p_50.fst)
            (Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var wr, Arg.var p_49.fst, ()) } fun p_a =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_a.fst, ()) }
              fun p_b =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_b.fst, Arg.imm 4, ()) }
              fun p_c =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_c.fst, ()) }
              fun p_d =>
            Expr.load i32 (Arg.var p_d.fst) fun dc =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var dc, ()) }
              fun p_e =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_e.fst, Arg.imm 4, ()) }
              fun p_f =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_f.fst, ()) }
              fun p_g =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var dc, ()) }
              fun p_h =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_h.fst, Arg.imm 4, ()) }
              fun p_i =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_i.fst, ()) }
              fun p_j =>
            Expr.load i32 (Arg.var p_j.fst) fun ld_sz =>
            Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm 32768, ()) }
              fun p_not =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var ld_sz, Arg.var p_not.fst, ()) } fun p_clr =>
            Expr.store (Arg.var (t := i32) p_clr.fst) (Arg.var p_g.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var p_49.fst, Arg.imm 1, ()) } fun p_n =>
              Expr.jump Js.fst (Arg.var p_n.fst, ())))
            (Expr.ret (Arg.var core_cnt, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public theorem ksc_unmark_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {top_end core_cnt sp wr : BitVec 32}
    {clSz0 ar : List (BitVec 32)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (htop_le : top_end.toNat ≤ E.acap)
    (hdi : KscDfsInv E ks top_end core_cnt sp wr clSz0 ar)
    (hm0 : KscMem E kPtr ks clSz0 ar R m0)
    (hQ : ∀ m', KscMem E kPtr ks ks.clSz ar R m' → Q (core_cnt, ()) m') :
    wp Γ Q X (kscUnmarkLoopExpr E kPtr core_cnt wr) m0 := by
  have hmc := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  dsimp only [kscUnmarkLoopExpr]
  refine wp_while_state1 (fun s : BitVec 32 × List (BitVec 32) => s.1)
    (fun s => core_cnt.toNat - s.1.toNat)
    (fun s m => s.1.toNat ≤ core_cnt.toNat ∧ s.2.length = E.maxCl ∧
      (∀ c < E.maxCl, s.2[c]? = ks.clSz[c]? ∨
        (c < ks.nc.toNat ∧ s.2[c]? = some (ks.clSz[c]?.getD 0#32 ||| 0x8000#32) ∧
          ∃ j, s.1.toNat ≤ j ∧ j < core_cnt.toNat ∧ (ar[wr.toNat + j]?.getD 0#32).toNat = c)) ∧
      KscMem E kPtr ks s.2 ar R m)
    (fun L hL => hL (0#32, clSz0) m0 ⟨Nat.zero_le _, hdi.hclsz_len,
      fun c hc => by
        rcases hdi.hclsz_eq c hc with h1 | ⟨h1, h2, j, hj, hje⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2, j, Nat.zero_le _, hj, hje⟩, hm0⟩) ?_
  rintro L ⟨ci, clSz⟩ m_i ⟨hci_le, hlen, hcs_inv, hm_i⟩ ih
  rw [Blocks.get_here]; dsimp only at hci_le hlen hcs_inv hm_i
  sym =>
    fstep
    ftactic =>
      refine ⟨fun hci_t => ?_, fun hci_f => ?_⟩
      · have hci_lt : ci.toNat < core_cnt.toNat := by
          simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hci_t
        have hwr_ci : (wr + ci).toNat = wr.toNat + ci.toNat := by
          unfold dimacsBound at hac
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by have := hdi.hwr_add; omega)]
        have hwr_ar : (wr + ci).toNat < ar.length := by
          rw [hwr_ci, hdi.har_len]; have := hdi.hwr_add; omega
        have hdc_lt : (ar[(wr + ci).toNat]'hwr_ar).toNat < ks.nc.toNat := by
          have h := hdi.hcore_ok ci.toNat hci_lt
          rw [← hwr_ci, List.getElem?_eq_getElem hwr_ar, Option.getD_some] at h; exact h
        have hdc_cs : (ar[(wr + ci).toNat]'hwr_ar).toNat < clSz.length := by
          rw [hlen]; have := hcl.nc_le; omega
        have hdc_kcs : (ar[(wr + ci).toNat]'hwr_ar).toNat < ks.clSz.length := by
          rw [hsh.clSz_len]; have := hcl.nc_le; omega
        have hci1 : (ci + 1#32).toNat = ci.toNat + 1 := by
          unfold dimacsBound at hac
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := hdi.hwr_add; omega)]
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pCs pCs_h _ hm'
            clear hm_i
            let dc := (ar[(wr + ci).toNat]'hwr_ar).toNat
            have hclr_eq : (clSz[dc]'hdc_cs &&& ~~~0x8000#32) = ks.clSz[dc]'hdc_kcs := by
              have h0 : (ks.clSz[dc]?.getD 0#32 &&& 0x8000#32) = 0#32 :=
                (hcl.cl_wf dc hdc_lt).2.2.2.1
              rw [List.getElem?_eq_getElem hdc_kcs, Option.getD_some] at h0
              rcases hcs_inv dc (by have := hcl.nc_le; omega) with heq | ⟨_, heq, _⟩
              · rw [List.getElem?_eq_getElem hdc_cs, List.getElem?_eq_getElem hdc_kcs,
                  Option.some.injEq] at heq
                rw [heq]; exact ksc_and_not_core _ h0
              · rw [List.getElem?_eq_getElem hdc_cs, List.getElem?_eq_getElem hdc_kcs,
                  Option.getD_some, Option.some.injEq] at heq
                rw [heq]; exact ksc_or_core_and_not _ h0
            let clSz' := clSz.set dc (ks.clSz[dc]'hdc_kcs)
            have hpCs : pCs = clSz' := by dsimp only [clSz', dc]; rw [pCs_h, ← hclr_eq]
            rw [hpCs] at hm'
            refine ih (ci + 1#32, clSz') _ (by dsimp only; rw [hci1]; omega)
              ⟨by dsimp only; rw [hci1]; omega, by simp [clSz', hlen], ?_, hm'⟩
            intro c hc
            by_cases hcd : c = dc
            · subst hcd; left; dsimp only [clSz']
              rw [List.getElem?_set_self hdc_cs, List.getElem?_eq_getElem hdc_kcs]
            · dsimp only [clSz']; rw [List.getElem?_set_ne (Ne.symm hcd)]
              rcases hcs_inv c hc with h1 | ⟨h1, h2, j, hj1, hj2, hje⟩
              · exact Or.inl h1
              · have hjne : j ≠ ci.toNat := by
                  intro hji; subst hji; apply hcd
                  rw [← hwr_ci, List.getElem?_eq_getElem hwr_ar, Option.getD_some] at hje
                  exact hje.symm
                exact Or.inr ⟨h1, h2, j, by rw [hci1]; omega, hj2, hje⟩
      · have hci_eq : ci.toNat = core_cnt.toNat := by
          have hc : ¬ ci.toNat < core_cnt.toNat := by
            simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hci_f
          omega
        have hcs_eq : clSz = ks.clSz := by
          apply List.ext_getElem
          · rw [hlen, hsh.clSz_len]
          · intro c hc1 hc2
            have hc_lt : c < E.maxCl := by rw [hlen] at hc1; exact hc1
            rcases hcs_inv c hc_lt with heq | ⟨_, _, j, hj1, hj2, _⟩
            · rw [List.getElem?_eq_getElem hc1, List.getElem?_eq_getElem hc2,
                Option.some.injEq] at heq
              exact heq
            · omega
        rw [hcs_eq] at hm_i
        sym => fstep; ftactic => exact hQ m_i hm_i

@[expose, reducible] public noncomputable def kscAntLoopExpr (E : KittenSub) (kPtr : BitVec 64)
    (nant aoff sp0 wr : BitVec 32) (Js_exit : Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i32]])
    (fun Js_3 =>
      Blocks.cons
        (fun p_77 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var p_77.snd.fst, Arg.var nant, ()) } fun p_78 =>
          Expr.jnz (Arg.var p_78.fst)
            (Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var p_77.fst, Arg.imm 1, ()) }
              fun p_79 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                args := (Arg.var p_79.fst, Arg.var wr, ()) } fun p_lt =>
            Expr.jnz (Arg.var p_lt.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var aoff, Arg.var p_77.snd.fst, ()) } fun p_a =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_a.fst, ()) }
                fun p_b =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_b.fst, Arg.imm 4, ()) } fun p_c =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_c.fst, ()) }
                fun p_d =>
              Expr.load i32 (Arg.var p_d.fst) fun dc =>
              Expr.group (sig := [[i32]])
                (fun _Js_n =>
                  Blocks.cons
                    (fun p_sp =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var p_77.snd.fst, Arg.imm 1, ()) } fun p_80 =>
                      Expr.jump Js_3.fst (Arg.var p_sp.fst, Arg.var p_80.fst, ()))
                    Blocks.nil)
                fun Js_n =>
                  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var dc, ()) }
                    fun p_e =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_e.fst, Arg.imm 4, ()) } fun p_f =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)),
                        Arg.var p_f.fst, ()) } fun p_g =>
                  Expr.load i32 (Arg.var p_g.fst) fun ld_5 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.and i32,
                      args := (Arg.var ld_5, Arg.imm 32768, ()) } fun p_m =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                      args := (Arg.var p_m.fst, Arg.imm 0, ()) } fun p_z =>
                  Expr.jnz (Arg.var p_z.fst)
                    (Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_77.fst, ()) }
                      fun p_h =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_h.fst, Arg.imm 4, ()) } fun p_i =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                          Arg.var p_i.fst, ()) } fun p_j =>
                    Expr.store (Arg.var (t := i32) dc) (Arg.var p_j.fst)
                      (Expr.let_
                        { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var p_77.fst, Arg.imm 1, ()) } fun p_k =>
                      Expr.jump Js_n.fst (Arg.var p_k.fst, ())))
                    (Expr.jump Js_n.fst (Arg.var p_77.fst, ())))
              (Expr.jump Js_exit (Arg.var p_77.fst, ())))
            (Expr.jump Js_exit (Arg.var p_77.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var sp0, Arg.imm 0, ())

public theorem ksc_ant_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {top_end core_cnt sp0 wr cid nant aoff : BitVec 32}
    {clSz ar0 : List (BitVec 32)} {Js_exit : Cont [i32]} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (htop_le : top_end.toNat ≤ E.acap)
    (hcid_lt : cid.toNat < ks.nc.toNat)
    (hnant_le : nant.toNat ≤ kittenClauseOff ks cid.toNat)
    (haoff_eq : aoff.toNat = kittenClauseOff ks cid.toNat - nant.toNat)
    (hant_lt : ∀ j < nant.toNat,
      (ks.arena[kittenClauseOff ks cid.toNat - nant.toNat + j]?.getD 0#32).toNat < cid.toNat)
    (hdi0 : KscDfsInv E ks top_end core_cnt sp0 wr clSz ar0)
    (hm0 : KscMem E kPtr ks clSz ar0 R m0)
    (hExit : ∀ sp' ar' m',
      KscDfsInv E ks top_end core_cnt sp' wr clSz ar' →
      kscStackWeight ks ar' ks.alen.toNat (sp'.toNat - ks.alen.toNat) ≤
        kscStackWeight ks ar0 ks.alen.toNat (sp0.toNat - ks.alen.toNat) +
          kscAntRem ks (kittenClauseOff ks cid.toNat) nant.toNat 0 →
      KscMem E kPtr ks clSz ar' R m' →
      Js_exit (sp', ()) m') :
    wp Γ Q X (kscAntLoopExpr E kPtr nant aoff sp0 wr Js_exit) m0 := by
  have hac := kittenSub_acap_bounds hE
  have hmc := kittenSub_maxCl_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hwf := hcl.cl_wf cid.toNat hcid_lt
  have hal_le := hcl.alen_le
  have hnc_le := hcl.nc_le
  let W0 := kscStackWeight ks ar0 ks.alen.toNat (sp0.toNat - ks.alen.toNat) +
    kscAntRem ks (kittenClauseOff ks cid.toNat) nant.toNat 0
  dsimp only [kscAntLoopExpr]
  refine wp_while_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32 × List (BitVec 32))
    (fun s => (s.1, s.2.1, ()))
    (fun s => nant.toNat - s.2.1.toNat)
    (fun s m => s.2.1.toNat ≤ nant.toNat ∧
      KscDfsInv E ks top_end core_cnt s.1 wr clSz s.2.2 ∧
      kscStackWeight ks s.2.2 ks.alen.toNat (s.1.toNat - ks.alen.toNat) +
        kscAntRem ks (kittenClauseOff ks cid.toNat) nant.toNat s.2.1.toNat ≤ W0 ∧
      KscMem E kPtr ks clSz s.2.2 R m)
    (fun L hL =>
      wp_jump_state (proj := fun s : BitVec 32 × BitVec 32 × List (BitVec 32) => (s.1, s.2.1, ()))
        (sp0, 0#32, ar0) rfl
        (hL _ m0 ⟨Nat.zero_le _, hdi0, Nat.le_refl _, hm0⟩)) ?_
  rintro L ⟨sp, ai, ar⟩ m_i ⟨hai_le, hdi, hw_le, hm_i⟩ ih
  rw [Blocks.get_here]; dsimp only at hai_le hdi hw_le hm_i
  sym =>
    fstep
    ftactic =>
      refine ⟨fun hai_t => ?_, fun _ => ?_⟩
      · have hai_lt : ai.toNat < nant.toNat := by
          simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hai_t
        have hsp1 : (sp + 1#32).toNat = sp.toNat + 1 := by
          unfold dimacsBound at hac
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := hdi.hwr_add; have := hdi.hsp_le_wr; omega)]
        sym =>
          fstep; fstep
          ftactic =>
            refine ⟨fun hsp_t => ?_, fun _ => ?_⟩
            · have hsp_lt : sp.toNat + 1 < wr.toNat := by
                have hc : (sp + 1#32).toNat < wr.toNat := by
                  simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hsp_t
                omega
              have haoff_ai : (aoff + ai).toNat =
                  kittenClauseOff ks cid.toNat - nant.toNat + ai.toNat := by
                unfold dimacsBound at hac
                rw [BitVec.toNat_add, haoff_eq, Nat.mod_eq_of_lt (by omega)]
              have haoff_al : (aoff + ai).toNat < ks.alen.toNat := by omega
              have haoff_ar : (aoff + ai).toNat < ar.length := by rw [hdi.har_len]; omega
              have hdc_eq : ar[(aoff + ai).toNat]'haoff_ar =
                  ks.arena[kittenClauseOff ks cid.toNat - nant.toNat + ai.toNat]?.getD 0#32 := by
                have ho := hdi.har_old (aoff + ai).toNat haoff_al
                rw [List.getElem?_eq_getElem haoff_ar] at ho
                rw [← haoff_ai, ← ho, Option.getD_some]
              have hdc_lt : (ar[(aoff + ai).toNat]'haoff_ar).toNat < ks.nc.toNat := by
                rw [hdc_eq]; have := hant_lt ai.toNat hai_lt; omega
              have hdc_ne_ff : ar[(aoff + ai).toNat]'haoff_ar ≠ 0xFFFFFFFF#32 := by
                intro hff; rw [hff] at hdc_lt
                have : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
              have hdc_cs : (ar[(aoff + ai).toNat]'haoff_ar).toNat < clSz.length := by
                rw [hdi.hclsz_len]; omega
              have hsp_ar : sp.toNat < ar.length := by
                rw [hdi.har_len]; have := hdi.hwr_add; omega
              have hai1 : (ai + 1#32).toNat = ai.toNat + 1 := by
                unfold dimacsBound at hac
                rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hrem :=
                kscAntRem_step ks (kittenClauseOff ks cid.toNat) nant.toNat ai.toNat hai_lt
              sym =>
                fstep; fstep; fstep; fstep; fstep
                ftactic =>
                  refine wp_unroll_group fun JsN hJsN => ?_
                  sym =>
                    fstep; fstep; fstep; fstep; fstep; fstep
                    ftactic =>
                      refine ⟨fun _ => ?_, fun _ => ?_⟩
                      · sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i _ pAr pAr_h _ hm'
                            clear hm_i
                            let ar' := ar.set sp.toNat (ar[(aoff + ai).toNat]'haoff_ar)
                            have hpAr : pAr = ar' := pAr_h
                            rw [hpAr] at hm'
                            refine ih (sp + 1#32, ai + 1#32, ar') _
                              (by dsimp only; rw [hai1]; omega)
                              ⟨by dsimp only; rw [hai1]; omega, ?_, ?_, hm'⟩
                            · refine ⟨hdi.hclsz_len, by simp [ar', hdi.har_len], hdi.hwr_add,
                                    by dsimp only; rw [hsp1]; have := hdi.hal_le_sp; omega,
                                    by dsimp only; rw [hsp1]; omega,
                                    fun i hi => by
                                      dsimp only [ar']
                                      rw [List.getElem?_set_ne (by have := hdi.hal_le_sp; omega)]
                                      exact hdi.har_old i hi,
                                    fun i hi1 hi2 => by
                                      dsimp only [ar']
                                      rw [List.getElem?_set_ne (by have := hdi.hwr_add; omega)]
                                      exact hdi.har_above i hi1 hi2,
                                    fun j hj => by
                                      dsimp only [ar']
                                      rw [List.getElem?_set_ne (by omega)]
                                      exact hdi.hcore_ok j hj,
                                    fun i hi1 hi2 => by
                                      dsimp only at hi2; rw [hsp1] at hi2
                                      by_cases his : i = sp.toNat
                                      · subst his; right; dsimp only [ar']
                                        rw [List.getElem?_set_self hsp_ar, Option.getD_some]
                                        exact hdc_lt
                                      · dsimp only [ar']; rw [List.getElem?_set_ne (Ne.symm his)]
                                        exact hdi.hstk_ok i hi1 (by omega),
                                    fun i hi1 hi2 hff => by
                                      dsimp only at hi2; rw [hsp1] at hi2
                                      by_cases his : i + 1 = sp.toNat
                                      · exfalso; dsimp only [ar'] at hff
                                        rw [his, List.getElem?_set_self hsp_ar,
                                          Option.getD_some] at hff
                                        exact hdc_ne_ff hff
                                      · dsimp only [ar'] at hff ⊢
                                        rw [List.getElem?_set_ne
                                          (by omega : sp.toNat ≠ i + 1)] at hff
                                        rw [List.getElem?_set_ne (by omega : sp.toNat ≠ i)]
                                        exact hdi.hstk_pair i hi1 (by omega) hff,
                                    fun c hc => by
                                      rcases hdi.hclsz_eq c hc with h1 | ⟨h1, h2, j, hj, hje⟩
                                      · exact Or.inl h1
                                      · right; refine ⟨h1, h2, j, hj, ?_⟩
                                        dsimp only [ar']
                                        rw [List.getElem?_set_ne (by omega)]; exact hje⟩
                            · dsimp only; rw [hsp1, hai1]
                              have hsub : sp.toNat + 1 - ks.alen.toNat =
                                  (sp.toNat - ks.alen.toNat) + 1 := by
                                have := hdi.hal_le_sp; omega
                              have hsp_eq : ks.alen.toNat + (sp.toNat - ks.alen.toNat) =
                                  sp.toNat := by have := hdi.hal_le_sp; omega
                              rw [hsub]
                              dsimp only [ar']
                              have hw_push := @kscStackWeight_push_cid ks ar ks.alen.toNat
                                (sp.toNat - ks.alen.toNat) (ar[(aoff + ai).toNat]'haoff_ar)
                                (by rw [hsp_eq]; exact hsp_ar) hdc_ne_ff
                              rw [hsp_eq] at hw_push
                              rw [hw_push, hdc_eq]; omega
                      · sym =>
                          fstep
                          ftactic =>
                            refine hJsN (sp, ()) m_i ?_
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fstep; fstep
                              ftactic =>
                                exact ih (sp, ai + 1#32, ar) _
                                  (by dsimp only; rw [hai1]; omega)
                                  ⟨by dsimp only; rw [hai1]; omega, hdi,
                                    by dsimp only; rw [hai1]; omega, hm_i⟩
            · sym =>
                fstep
                ftactic => exact hExit sp ar m_i hdi (by omega) hm_i
      · sym =>
          fstep
          ftactic => exact hExit sp ar m_i hdi (by omega) hm_i

/-! ## 3. Main DFS Loop (`ksc_dfs_loop_wp`) & `kitten_save_core_to_top_wp` -/

public theorem ksc_dfs_inv_emit_core {E : KittenSub} {ks : KittenState}
    {top_end core_cnt sp_m2 wr dc : BitVec 32} {clSz ar : List (BitVec 32)}
    (hdi : KscDfsInv E ks top_end core_cnt sp_m2 wr clSz ar)
    (hwr_gt : sp_m2.toNat + 1 < wr.toNat)
    (hwr_sub : (wr - 1#32).toNat = wr.toNat - 1)
    (hcc1 : (core_cnt + 1#32).toNat = core_cnt.toNat + 1)
    (hdc_lt : dc.toNat < ks.nc.toNat)
    (hdc_cs : dc.toNat < clSz.length)
    (hwr_ar : (wr - 1#32).toNat < ar.length)
    (hcs_dc_eq : clSz[dc.toNat]'hdc_cs = ks.clSz[dc.toNat]?.getD 0#32) :
    KscDfsInv E ks top_end (core_cnt + 1#32) sp_m2 (wr - 1#32)
      (clSz.set dc.toNat (clSz[dc.toNat]'hdc_cs ||| 0x8000#32))
      (ar.set (wr - 1#32).toNat dc) :=
  ⟨by simp [hdi.hclsz_len], by simp [hdi.har_len],
    by rw [hwr_sub, hcc1]; have := hdi.hwr_add; omega,
    hdi.hal_le_sp, by omega,
    fun i hi => by
      rw [List.getElem?_set_ne (by have := hdi.hal_le_sp; omega)]
      exact hdi.har_old i hi,
    fun i hi1 hi2 => by
      rw [List.getElem?_set_ne (by have := hdi.hwr_add; omega)]
      exact hdi.har_above i hi1 hi2,
    fun j hj => by
      rw [hcc1] at hj
      by_cases hj0 : j = 0
      · subst hj0; simp only [Nat.add_zero]
        rw [List.getElem?_set_self hwr_ar, Option.getD_some]; exact hdc_lt
      · rw [List.getElem?_set_ne (by omega)]
        have hidx : (wr - 1#32).toNat + j = wr.toNat + (j - 1) := by omega
        rw [hidx]; exact hdi.hcore_ok (j - 1) (by omega),
    fun i hi1 hi2 => by
      rw [List.getElem?_set_ne (by omega)]
      exact hdi.hstk_ok i hi1 hi2,
    fun i hi1 hi2 hff => by
      rw [List.getElem?_set_ne (by omega)] at hff
      rw [List.getElem?_set_ne (by omega)]
      exact hdi.hstk_pair i hi1 hi2 hff,
    fun c hc => by
      by_cases hcd : c = dc.toNat
      · subst hcd; right
        refine ⟨hdc_lt, ?_, 0, by rw [hcc1]; omega, ?_⟩
        · rw [List.getElem?_set_self hdc_cs, hcs_dc_eq]
        · simp only [Nat.add_zero]
          rw [List.getElem?_set_self hwr_ar, Option.getD_some]
      · rw [List.getElem?_set_ne (Ne.symm hcd)]
        rcases hdi.hclsz_eq c hc with h1 | ⟨h1, h2, j, hj, hje⟩
        · exact Or.inl h1
        · right; refine ⟨h1, h2, j + 1, by rw [hcc1]; omega, ?_⟩
          rw [List.getElem?_set_ne (by omega)]
          have hidx : (wr - 1#32).toNat + (j + 1) = wr.toNat + j := by omega
          rw [hidx]; exact hje⟩

public theorem ksc_dfs_inv_push_pair {E : KittenSub} {ks : KittenState}
    {top_end core_cnt sp wr cid_bv : BitVec 32} {clSz ar : List (BitVec 32)}
    (hdi : KscDfsInv E ks top_end core_cnt sp wr clSz ar)
    (hsp_gt : ks.alen.toNat < sp.toNat)
    (hsp_sub : (sp - 1#32).toNat = sp.toNat - 1)
    (hsp1_add : ((sp - 1#32) + 1#32).toNat = (sp - 1#32).toNat + 1)
    (hsp1_1_add : ((sp - 1#32) + 1#32 + 1#32).toNat = (sp - 1#32).toNat + 2)
    (hsp2_le : (sp - 1#32).toNat + 2 ≤ wr.toNat)
    (hsp_ar : (sp - 1#32).toNat < ar.length)
    (hsp1_ar : ((sp - 1#32) + 1#32).toNat < ar.length)
    (hcid_ne : cid_bv ≠ 0xFFFFFFFF#32) (hcid_lt : cid_bv.toNat < ks.nc.toNat) :
    KscDfsInv E ks top_end core_cnt ((sp - 1#32) + 1#32 + 1#32) wr clSz
      ((ar.set (sp - 1#32).toNat cid_bv).set ((sp - 1#32).toNat + 1) 0xFFFFFFFF#32) :=
  ⟨hdi.hclsz_len, by simp [hdi.har_len], hdi.hwr_add,
    by rw [hsp1_1_add]; omega, by rw [hsp1_1_add]; omega,
    fun i hi => by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hdi.har_old i hi,
    fun i hi1 hi2 => by
      rw [List.getElem?_set_ne (by have := hdi.hwr_add; omega),
        List.getElem?_set_ne (by have := hdi.hwr_add; omega)]
      exact hdi.har_above i hi1 hi2,
    fun j hj => by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hdi.hcore_ok j hj,
    fun i hi1 hi2 => by
      rw [hsp1_1_add] at hi2
      by_cases h1 : i = (sp - 1#32).toNat + 1
      · subst h1; left
        rw [List.getElem?_set_self (by rw [List.length_set, ← hsp1_add]; exact hsp1_ar),
          Option.getD_some]
      · by_cases h2 : i = (sp - 1#32).toNat
        · subst h2; right
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hsp_ar, Option.getD_some]
          exact hcid_lt
        · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
          exact hdi.hstk_ok i hi1 (by omega),
    fun i hi1 hi2 hff => by
      rw [hsp1_1_add] at hi2
      by_cases h1 : i = (sp - 1#32).toNat
      · subst h1
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hsp_ar, Option.getD_some]
        exact hcid_lt
      · by_cases h2 : i + 1 = (sp - 1#32).toNat
        · exfalso
          rw [h2, List.getElem?_set_ne (by omega), List.getElem?_set_self hsp_ar,
            Option.getD_some] at hff
          exact hcid_ne hff
        · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at hff
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
          exact hdi.hstk_pair i hi1 (by omega) hff,
    fun c hc => by
      rcases hdi.hclsz_eq c hc with h1 | ⟨h1, h2, j, hj, hje⟩
      · exact Or.inl h1
      · right; refine ⟨h1, h2, j, hj, ?_⟩
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact hje⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
