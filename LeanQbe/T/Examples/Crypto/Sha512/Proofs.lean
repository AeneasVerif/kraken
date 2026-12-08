/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha512.ProofsWp
public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.SemExt.CT
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.FlatLemmas

/-!
# Verified Constant-Time Proofs for FIPS 180-4 SHA-512 & RFC 2104 HMAC (`Sha512.Proofs`)
Proves (`≤ std3`, `0` sorry, `0` warnings): DOIT CT (`ObsSem.ct`, `Func.IsCT`, noninterference)
and re-exports `Sha512.ProofsWp` (`Func.wp` contracts for all core SHA-512 / HMAC procedures).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha512

open LeanQbe.T
open LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open Std.ExtHashMap

section ConstantTime

open Detail

@[expose] public def iterLeak : Nat → Nat → (Nat → LeakTrace) → LeakTrace
  | _, 0, _ => [] | i, n + 1, f => f i ++ iterLeak (i + 1) n f
@[expose] public def forLeak (n : Nat) (f : Nat → LeakTrace) : LeakTrace :=
  iterLeak 0 n (fun i => [.branch true] ++ f i) ++ [.branch false]
private theorem iterLeak_append_one (i n : Nat) (f : Nat → LeakTrace) :
    iterLeak i n f ++ f (i + n) = iterLeak i (n + 1) f := by
  induction n generalizing i with
  | zero => simp [iterLeak]
  | succ k ih =>
    simpa [iterLeak, List.append_assoc, Nat.add_assoc, Nat.add_comm 1 k] using ih (i + 1)
private theorem trace_loop_step (tr : LeakTrace) (i : Nat) (body : Nat → LeakTrace) :
    (tr ++ iterLeak 0 i fun j => [.branch true] ++ body j) ++ [.branch true] ++ body i =
      tr ++ iterLeak 0 (i + 1) fun j => [.branch true] ++ body j := by
  rw [List.append_assoc, List.append_assoc]; congr 1
  simpa only [Nat.zero_add] using iterLeak_append_one 0 i (fun j => [.branch true] ++ body j)
private theorem wpGen_ct_ret {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {vs : Tup (Arg Val) rs} {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.ret vs) m tr = Q (vals vs) m tr := rfl
private theorem wpGen_ct_let {Γ : WpEnvG LeakTrace} {rs : List Ty} {t₀ : Ty} {ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {op : Op Val (t₀ :: ts)}
    {k : Tup Val (t₀ :: ts) → Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.let_ op k) m tr = op.wp (fun vs =>
      SemExt.OpCode.isDoitSafe op.code = true ∧ wpGen ObsSem.ct Γ Q X (k vs) m tr) := rfl
private theorem wpGen_ct_load {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {t : Ty} {a : Arg Val i64} {k : Val t → Expr Val (ContG LeakTrace) rs}
    {m : Mem 64} {tr : LeakTrace} : wpGen ObsSem.ct Γ Q X (.load t a k) m tr = (∃ v, loadVal m t
      a.val = some v ∧ wpGen ObsSem.ct Γ Q X (k v) m (tr ++ [.load t a.val])) := rfl
private theorem wpGen_ct_store {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {t : Ty} {v : Arg Val t} {a : Arg Val i64} {k : Expr Val (ContG
      LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} : wpGen ObsSem.ct Γ Q X (.store v a k) m tr =
      (storeOk m t a.val ∧ wpGen ObsSem.ct Γ Q X k (storeMem m t a.val v.val) (tr ++
        [.store t a.val])) := rfl
private theorem wpGen_ct_jnz {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {c : Arg Val Ty.bool} {t e : Expr Val (ContG LeakTrace) rs}
    {m : Mem 64} {tr : LeakTrace} : wpGen ObsSem.ct Γ Q X (.jnz c t e) m tr = ((c.val = true →
      wpGen ObsSem.ct Γ Q X t m (tr ++ [.branch c.val])) ∧ (c.val = false → wpGen ObsSem.ct Γ Q X e
      m (tr ++ [.branch c.val]))) := rfl
private theorem wpGen_ct_jump {Γ : WpEnvG LeakTrace} {rs ts : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {J : ContG LeakTrace ts} {args : Tup (Arg Val) ts} {m : Mem 64}
    {tr : LeakTrace} : wpGen ObsSem.ct Γ Q X (.jump J args) m tr = J (vals args) m tr := rfl
local syntax "t_ct_unfold" : tactic
local macro_rules | `(tactic| t_ct_unfold) => `(tactic|
  simp only [wpGen_ct_ret, wpGen_ct_let, wpGen_ct_load, wpGen_ct_store, wpGen_ct_jnz,
    wpGen_ct_jump, Op.wp, op1, op2, op3, vals, Arg.val, Blocks.get_here, Blocks.get_there,
    OpCode.isDoitSafe, Ty.hasFloat, Ty.bswapOk, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_false, OpCode.wp_add, OpCode.wp_sub, OpCode.wp_and, OpCode.wp_or, OpCode.wp_xor,
    OpCode.wp_not, OpCode.wp_shl, OpCode.wp_lshr, OpCode.wp_rotr, OpCode.wp_bswap, OpCode.wp_cmp,
    OpCode.wp_copy, lift1, lift2, liftCmp, cast_eq, eq_self, true_and, and_true])
private theorem wpGen_ct_call_has {Γ : WpEnvG LeakTrace} {rs as bs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} (P : PostG
      LeakTrace bs) (hp : Γ.call f as bs (vals args) m (tr ++ [.call f]) P (fun _ _ _ _ _ =>
      False)) (hk : ∀ r m' tr', P r m' tr' → wpGen ObsSem.ct Γ Q X (k r) m' tr') :
    wpGen ObsSem.ct Γ Q X (.call f args k) m tr :=
  ⟨P, fun _ _ _ _ _ => False, hp, hk, fun _ _ _ _ _ hf => False.elim hf⟩
private theorem wpGen_ct_join_group {Γ : WpEnvG LeakTrace} {rs ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} {bodies : Tup
      (ContG LeakTrace) [ts] → Blocks Val (ContG LeakTrace) rs [ts]} {entry : Tup (ContG LeakTrace)
      [ts] → Expr Val (ContG LeakTrace) rs} (P : Tup Val ts → Mem 64 → LeakTrace → Prop) (hb :
      ∀ (J : ContG LeakTrace ts) xs m' tr', P xs m' tr' → wpGen ObsSem.ct Γ Q X ((bodies (J,
        ())).get .here xs) m' tr') (he : ∀ (J : ContG LeakTrace ts), (∀ xs m' tr', P xs m' tr' →
      J xs m' tr') → wpGen ObsSem.ct Γ Q X (entry (J, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.group bodies entry) m tr := by
  rintro ⟨J, ⟨⟩⟩ hcl; have hcl' := (closedG_iff ObsSem.ct Γ Q X (bodies (J, ())) (J, ())).mp hcl
  exact he J fun xs m' tr' hp => hcl' ts .here xs m' tr' (hb J xs m' tr' hp)
private theorem wpGen_ct_loop_group {Γ : WpEnvG LeakTrace} {rs ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} {bodies : Tup
      (ContG LeakTrace) [ts] → Blocks Val (ContG LeakTrace) rs [ts]} {entry : Tup (ContG LeakTrace)
      [ts] → Expr Val (ContG LeakTrace) rs} (Inv : Nat → Tup Val ts → Mem 64 → LeakTrace → Prop)
    (hb : ∀ (J : ContG LeakTrace ts) n xs m' tr', (∀ n' ys m'' tr'', n' < n → Inv n' ys m'' tr''
        → J ys m'' tr'') → Inv n xs m' tr' → wpGen ObsSem.ct Γ Q X ((bodies (J, ())).get .here xs)
      m' tr') (he : ∀ (J : ContG LeakTrace ts), (∀ n xs m' tr', Inv n xs m' tr' → J xs m' tr') →
      wpGen ObsSem.ct Γ Q X (entry (J, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.group bodies entry) m tr := by
  rintro ⟨J, ⟨⟩⟩ hcl; have hcl' := (closedG_iff ObsSem.ct Γ Q X (bodies (J, ())) (J, ())).mp hcl
  exact he J fun n => Nat.strongRecOn n fun k ih xs m' tr' hinv => hcl' ts .here xs m' tr'
    (hb J k xs m' tr' (fun n' ys m'' tr'' hlt h => ih n' hlt ys m'' tr'' h) hinv)
private theorem wpGen_ct_initKRange {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {kptr : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (count start : Nat) (hbound : start + count ≤ 80)
    {m : Mem 64} {tr : LeakTrace} (hm : (region kptr 640 ⋆ R) m) (hk : ∀ m', (region kptr 640 ⋆
      R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ iterLeak start count fun i =>
      [.store i64 (kptr + BitVec.ofNat 64 (8 * i))])) :
    wpGen ObsSem.ct Γ Q X (initKRangeK kptr count start k) m tr := by
  induction count generalizing start m tr with
  | zero => simpa [initKRangeK, iterLeak] using hk m hm
  | succ c ih =>
    dsimp only [initKRangeK]; t_ct_unfold
    have hst := store_region_u64 (k512Imm start) (a := kptr) (len := 640) (off := 8 * start)
      (by omega) (by decide) hm
    exact ⟨hst.1, ih (start + 1) (by omega) hst.2 fun m' hm' => by
      simpa only [iterLeak, ← List.append_assoc] using hk m' hm'⟩
private theorem wpGen_ct_for1 {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {lim : Arg Val i64} {nLim : BitVec 64} (hlim : lim.val = nLim)
    (step : Val i64 → ContG LeakTrace [i64] → Expr Val (ContG LeakTrace) rs)
    {k : Expr Val (ContG LeakTrace) rs} (Inv : Nat → Mem 64 → Prop) (lstep : Nat → LeakTrace)
    {m : Mem 64} {tr : LeakTrace} (hm : Inv 0 m) (hstep : ∀ J i m' tr', i < nLim.toNat → Inv i m' →
      tr' = tr ++ iterLeak 0 i (fun j => [.branch true] ++ lstep j) ++ [.branch true] →
      (∀ m'' tr'', Inv (i + 1) m'' → tr'' = tr' ++ lstep i → J (BitVec.ofNat 64 (i + 1), ()) m''
        tr'') → wpGen ObsSem.ct Γ Q X (step (BitVec.ofNat 64 i) J) m' tr') (hk : ∀ m',
      Inv nLim.toNat m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ forLeak nLim.toNat lstep)) :
    wpGen ObsSem.ct Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Js =>
        .group (sig := [[i64]]) (fun Ls => .cons (fun p =>
            .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool rfl, args := (.var p.1, lim,
              ()) } fun c => .jnz (.var c.1) (step p.1 Ls.1) (.jump Js.1 ())) .nil)
          fun Ls => .jump Ls.1 (.imm 0#64, ())) m tr := by
  subst hlim
  refine wpGen_ct_join_group (fun _ m' tr' => Inv lim.val.toNat m' ∧ tr' = tr ++
      forLeak lim.val.toNat lstep) ?_ ?_
  · exact fun _ _ m' tr' ⟨hm', htr'⟩ => htr' ▸ hk m' hm'
  · intro Jdone hJdone
    refine wpGen_ct_loop_group (fun n (idx, _) m' tr' => n ≤ lim.val.toNat ∧
        idx = BitVec.ofNat 64 (lim.val.toNat - n) ∧ Inv (lim.val.toNat - n) m' ∧
        tr' = tr ++ iterLeak 0 (lim.val.toNat - n) fun j => [.branch true] ++ lstep j) ?_ ?_
    · intro J n (idx, _) m' tr' ih ⟨hn, hidx, hm', htr'⟩
      t_ct_unfold; dsimp only [CmpOp.evalBits]; let i := lim.val.toNat - n
      have hult := bv64_ult_iff (i := i) (c := lim.val) (by omega); rw [← hidx] at hult
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · have hi := hult.1 hc; rw [hc, hidx]
        refine hstep J i m' _ hi hm' (htr' ▸ rfl) fun m'' tr'' hm'' htr'' => ?_
        have hsub : lim.val.toNat - (lim.val.toNat - (i + 1)) = i + 1 := by omega
        refine ih (lim.val.toNat - (i + 1)) _ _ _ (by omega)
          ⟨by omega, by rw [hsub], by rw [hsub]; exact hm'', ?_⟩
        rw [hsub, htr'', htr']; exact trace_loop_step tr i lstep
      · have := hult.2 hc; have heq : i = lim.val.toNat := by omega
        rw [hc]; refine hJdone () _ _ ⟨heq ▸ hm', ?_⟩
        simp only [htr', i, heq, forLeak, List.append_assoc]
    · intro J hJ; t_ct_unfold; exact hJ lim.val.toNat (0#64, ()) m tr
        ⟨Nat.le_refl _, by simp, (Nat.sub_self _).symm ▸ hm, by simp [iterLeak]⟩
private theorem wpGen_ct_zeroU64 {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} (dst count : BitVec 64)
    {len : Nat} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hfit : 8 * count.toNat ≤ len) (hle : len ≤ 2 ^ 64)
    (hm : (region dst len ⋆ R) m) (hk : ∀ m', (region dst len ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m'
      (tr ++ forLeak count.toNat fun i => [.store i64 (dst + BitVec.ofNat 64 (8 * i))])) :
    wpGen ObsSem.ct Γ Q X (zeroU64K dst count k) m tr := by
  refine wpGen_ct_for1 (lim := .imm count) (nLim := count) rfl (k := k)
    (step := fun idx J => .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (o, _) =>
      .let_ (op2 (.add i64) (.var dst) (.var o)) fun (p, _) => .store (t := i64) (.imm 0#64)
        (.var p) (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (nx, _) => .jump J (.var nx, ())))
    (fun _ m' => (region dst len ⋆ R) m') (fun i => [.store i64 (dst + BitVec.ofNat 64 (8 * i))])
    hm ?_ hk
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold; rw [bv64_shl3_eq]
  have hst := store_region_u64 0#64 (a := dst) (len := len) (off := 8 * i) (by omega) hle hm'
  exact ⟨hst.1, bv64_ofNat_add_one i ▸ hJ _ _ hst.2 rfl⟩
private theorem wpGen_ct_copyBytes {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} (dst src nBytes : BitVec 64)
    {dlen slen : Nat} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hd : nBytes.toNat ≤ dlen) (hs : nBytes.toNat ≤ slen)
    (hdle : dlen ≤ 2 ^ 64) (hsle : slen ≤ 2 ^ 64) (hm : (region dst dlen ⋆ region src slen ⋆ R) m)
    (hk : ∀ m', (region dst dlen ⋆ region src slen ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m'
      (tr ++ forLeak nBytes.toNat fun i =>
        [.load i8 (src + BitVec.ofNat 64 i), .store i8 (dst + BitVec.ofNat 64 i)])) :
    wpGen ObsSem.ct Γ Q X (copyBytesK dst src nBytes k) m tr := by
  refine wpGen_ct_for1 (lim := .var nBytes) (nLim := nBytes) rfl (k := k)
    (step := fun idx J => .let_ (op2 (.add i64) (.var src) (.var idx)) fun (sp, _) =>
      .load i8 (.var sp) fun b => .let_ (op2 (.add i64) (.var dst) (.var idx)) fun (dp, _) =>
      .store (.var b) (.var dp) (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (nx, _) =>
      .jump J (.var nx, ()))) (fun _ m' => (region dst dlen ⋆ region src slen ⋆ R) m')
    (fun i => [.load i8 (src + BitVec.ofNat 64 i), .store i8 (dst + BitVec.ofNat 64 i)]) hm ?_ hk
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold
  have ⟨v, hv⟩ := loadVal_region_u8 (a := src) (len := slen) (i := i) (R := region dst dlen ⋆ R)
    (by omega) hsle (sep_cast hm' (by ac_rfl))
  have hst := store_region_u8 v (a := dst) (len := dlen) (i := i) (R := region src slen ⋆ R)
    (by omega) hdle (sep_cast hm' (by ac_rfl))
  exact ⟨v, hv, hst.1, bv64_ofNat_add_one i ▸
    hJ _ _ (sep_cast hst.2 (by ac_rfl)) (by simp [List.append_assoc])⟩
private theorem wpGen_ct_xorPadBlock {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} (dst src padWord : BitVec 64)
    {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace}
    (hm : (region dst 128 ⋆ region src 128 ⋆ R) m)
    (hk : ∀ m', (region dst 128 ⋆ region src 128 ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m'
      (tr ++ forLeak 16 fun i =>
        [.load i64 (src + BitVec.ofNat 64 (8 * i)), .store i64 (dst + BitVec.ofNat 64 (8 * i))])) :
    wpGen ObsSem.ct Γ Q X (xorPadBlockK dst src padWord k) m tr := by
  refine wpGen_ct_for1 (lim := .imm 16#64) (nLim := 16#64) rfl (k := k)
    (step := fun idx J => .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (o, _) =>
      .let_ (op2 (.add i64) (.var src) (.var o)) fun (sp, _) => .load i64 (.var sp) fun v =>
      .let_ (op2 (.xor i64) (.var v) (.imm padWord)) fun (x, _) =>
      .let_ (op2 (.add i64) (.var dst) (.var o)) fun (dp, _) => .store (.var x) (.var dp)
        (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (nx, _) => .jump J (.var nx, ())))
    (fun _ m' => (region dst 128 ⋆ region src 128 ⋆ R) m')
    (fun i => [.load i64 (src + BitVec.ofNat 64 (8 * i)),
      .store i64 (dst + BitVec.ofNat 64 (8 * i))]) hm ?_ hk
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold; rw [bv64_shl3_eq]
  rw [show (16#64 : BitVec 64).toNat = 16 by decide] at hi
  have ⟨v, hv⟩ := loadVal_region_u64 (a := src) (len := 128) (off := 8 * i)
    (R := region dst 128 ⋆ R) (by omega) (by decide) (sep_cast hm' (by ac_rfl))
  have hst := store_region_u64 (v ^^^ padWord) (a := dst) (len := 128) (off := 8 * i)
    (R := region src 128 ⋆ R) (by omega) (by decide) (sep_cast hm' (by ac_rfl))
  exact ⟨v, hv, hst.1, bv64_ofNat_add_one i ▸
    hJ _ _ (sep_cast hst.2 (by ac_rfl)) (by simp [List.append_assoc])⟩
private theorem wpGen_ct_round1K {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} (a b c d e f g h kt wt : BitVec 64) (k : BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG
      LeakTrace) rs) {m : Mem 64} {tr : LeakTrace} (hk : ∀ a' b' c' d' e' f' g' h',
      wpGen ObsSem.ct Γ Q X (k a' b' c' d' e' f' g' h') m tr) :
    wpGen ObsSem.ct Γ Q X (sha512Round1K a b c d e f g h kt wt k) m tr := by
  dsimp only [sha512Round1K]; t_ct_unfold; exact hk _ _ _ _ _ _ _ _
@[expose] public def loads8 (st : BitVec 64) : LeakTrace :=
  ([st, st + 8, st + 16, st + 24, st + 32, st + 40, st + 48, st + 56] : List _).map (.load i64)
@[expose] public def stores8 (st : BitVec 64) : LeakTrace :=
  ([st, st + 8, st + 16, st + 24, st + 32, st + 40, st + 48, st + 56] : List _).map (.store i64)
@[expose] public def sha512InitKLeak (kptr : BitVec 64) : LeakTrace :=
  iterLeak 0 80 fun i => [.store i64 (kptr + BitVec.ofNat 64 (8 * i))]
@[expose] public def sha512InitIvLeak (st : BitVec 64) : LeakTrace := stores8 st
@[expose] public def sha512StoreBeLeak (out st : BitVec 64) : LeakTrace := forLeak 8 fun i =>
  [.load i64 (st + BitVec.ofNat 64 (8 * i)), .store i64 (out + BitVec.ofNat 64 (8 * i))]
@[expose] public def doWhileLeak (start count : Nat) (body : Nat → LeakTrace) : LeakTrace :=
  iterLeak start count fun i => body i ++ [.branch (decide (i + 1 < start + count))]
private theorem bv64_add1_ult {i : Nat} (hi : i + 1 < 2 ^ 64) (c : BitVec 64) :
    CmpOp.ult.evalBits (BitVec.ofNat 64 i + (1 : BitVec 64)) c = decide (i + 1 < c.toNat) := by
  simp only [CmpOp.evalBits, BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat,
    show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt hi]
@[expose] public def sha512CompressWLeak (st blk kptr wptr : BitVec 64) : LeakTrace :=
  loads8 st ++ doWhileLeak 0 16 (fun i => [.load i64 (blk + BitVec.ofNat 64 (8 * i)),
    .store i64 (wptr + BitVec.ofNat 64 (8 * i)), .load i64 (kptr + BitVec.ofNat 64 (8 * i))]) ++
  doWhileLeak 16 64 (fun i => [.load i64 (wptr + BitVec.ofNat 64 (8 * (i % 16))),
    .load i64 (wptr + BitVec.ofNat 64 (8 * ((i + 1) % 16))), .load i64 (wptr + BitVec.ofNat 64
      (8 * ((i + 9) % 16))), .load i64 (wptr + BitVec.ofNat 64 (8 * ((i + 14) % 16))),
    .store i64 (wptr + BitVec.ofNat 64 (8 * (i % 16))), .load i64 (kptr + BitVec.ofNat 64
      (8 * i))]) ++ stores8 st
@[expose] public def sha512CompressLeak (st blk wk : BitVec 64) : LeakTrace :=
  [.call "sha512_init_k"] ++ sha512InitKLeak wk ++ [.call "sha512_compress_w"] ++
  sha512CompressWLeak st blk wk (wk + 640)
private theorem store8_ct (a v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (region a 64 ⋆ R) m) :
    let m1 := storeMem m i64 a v0; let m2 := storeMem m1 i64 (a + 8) v1
    let m3 := storeMem m2 i64 (a + 16) v2; let m4 := storeMem m3 i64 (a + 24) v3
    let m5 := storeMem m4 i64 (a + 32) v4; let m6 := storeMem m5 i64 (a + 40) v5
    let m7 := storeMem m6 i64 (a + 48) v6; storeOk m i64 a ∧ storeOk m1 i64 (a + 8) ∧ storeOk m2
    i64 (a + 16) ∧ storeOk m3 i64 (a + 24) ∧ storeOk m4 i64 (a + 32) ∧ storeOk m5 i64 (a + 40) ∧
    storeOk m6 i64 (a + 48) ∧ storeOk m7 i64 (a + 56) ∧ (region a 64 ⋆ R) (storeMem m7 i64 (a +
    56) v7) := by
  have st v o {m' : Mem 64} (ho : o + 8 ≤ 64) (h : (region a 64 ⋆ R) m') :=
    store_region_u64 v (a := a) (len := 64) (off := o) ho (by decide) h
  have s0 := st v0 0 (by decide) hm
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at s0
  have s1 := st v1 8 (by decide) s0.2; have s2 := st v2 16 (by decide) s1.2
  have s3 := st v3 24 (by decide) s2.2; have s4 := st v4 32 (by decide) s3.2
  have s5 := st v5 40 (by decide) s4.2; have s6 := st v6 48 (by decide) s5.2
  have s7 := st v7 56 (by decide) s6.2
  exact ⟨s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1, s7.2⟩
public theorem sha512InitK_ct (Γ : WpEnvG LeakTrace) {kptr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []} {X : XPostG LeakTrace} (hm : (region
      kptr 640 ⋆ R) m) (hk : ∀ m', (region kptr 640 ⋆ R) m' → Q () m' (tr ++ sha512InitKLeak
      kptr)) : Func.wpGen ObsSem.ct Γ sha512InitKFn.body (kptr, ()) m tr Q X :=
  wpGen_ct_initKRange 80 0 (by decide) hm hk
public theorem sha512InitIv_ct (Γ : WpEnvG LeakTrace) {st : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []} {X : XPostG LeakTrace} (hm : (region
      st 64 ⋆ R) m) (hk : ∀ m', (region st 64 ⋆ R) m' → Q () m' (tr ++ sha512InitIvLeak st)) :
    Func.wpGen ObsSem.ct Γ sha512InitIvFn.body (st, ()) m tr Q X := by
  dsimp only [Func.wpGen, sha512InitIvFn, sha512InitIvLeak, stores8]; t_ct_unfold
  have s := store8_ct st initState512.h0 initState512.h1 initState512.h2 initState512.h3
    initState512.h4 initState512.h5 initState512.h6 initState512.h7 hm
  exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.1, by simpa [sha512InitIvLeak, stores8, List.append_assoc,
      BitVec.ofNat_eq_ofNat] using hk _ s.2.2.2.2.2.2.2.2⟩
public theorem sha512StoreBe_ct (Γ : WpEnvG LeakTrace) {out st : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    (hm : (region out 64 ⋆ region st 64 ⋆ R) m)
    (hk : ∀ m', (region out 64 ⋆ region st 64 ⋆ R) m' → Q () m' (tr ++ sha512StoreBeLeak out st)) :
    Func.wpGen ObsSem.ct Γ sha512StoreBeFn.body (out, st, ()) m tr Q X := by
  refine wpGen_ct_for1 (lim := .imm 8#64) (nLim := 8#64) rfl (k := .ret (rs := []) ())
    (step := fun idx J => .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (o, _) =>
      .let_ (op2 (.add i64) (.var st) (.var o)) fun (sp, _) => .load i64 (.var sp) fun v =>
      .let_ (op1 (.bswap i64) (.var v)) fun (b, _) => .let_ (op2 (.add i64) (.var out) (.var o))
        fun (op, _) => .store (.var b) (.var op) (.let_ (op2 (.add i64) (.var idx) (.imm 1))
          fun (nx, _) => .jump J (.var nx, ())))
    (fun _ m' => (region out 64 ⋆ region st 64 ⋆ R) m') (fun i =>
      [.load i64 (st + BitVec.ofNat 64 (8 * i)), .store i64 (out + BitVec.ofNat 64 (8 * i))])
    hm ?_ (fun m' hm' => by simpa [wpGen, sha512StoreBeLeak] using hk m' hm')
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold; rw [bv64_shl3_eq]
  rw [show (8#64 : BitVec 64).toNat = 8 by decide] at hi
  have ⟨v, hv⟩ := loadVal_region_u64 (a := st) (len := 64) (off := 8 * i) (R := region out 64 ⋆ R)
    (by omega) (by decide) (sep_cast hm' (by ac_rfl))
  have hst := store_region_u64 (bswapBits v) (a := out) (len := 64) (off := 8 * i)
    (R := region st 64 ⋆ R) (by omega) (by decide) (sep_cast hm' (by ac_rfl))
  exact ⟨v, hv, hst.1, bv64_ofNat_add_one i ▸ hJ _ _ (sep_cast hst.2 (by ac_rfl))
    (by simp [List.append_assoc])⟩
private theorem wpGen_ct_doWhile8_step {Γ : WpEnvG LeakTrace}
    {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    {Jloop : ContG LeakTrace [i64, i64, i64, i64, i64, i64, i64, i64, i64]}
    {Jdone : ContG LeakTrace [i64, i64, i64, i64, i64, i64, i64, i64]}
    {body : Nat → LeakTrace} {Inv : Mem 64 → Prop} {start count n : Nat}
    {idx a b c d e f g h : BitVec 64} {m : Mem 64} {tr0 tr' : LeakTrace}
    (hn1 : 1 ≤ n) (hnc : n ≤ count) (hbnd : start + count < 2 ^ 64)
    (hidx : idx = BitVec.ofNat 64 (start + count - n)) (hm : Inv m)
    (htr : tr' = tr0 ++ iterLeak start (count - n) (fun j => body j ++
        [.branch (decide (j + 1 < start + count))]) ++ body (start + count - n))
    (ih : ∀ n' ys m' tr'', n' < n → 1 ≤ n' ∧ n' ≤ count ∧
      ys.1 = BitVec.ofNat 64 (start + count - n') ∧ Inv m' ∧ tr'' = tr0 ++ iterLeak start
        (count - n') (fun j => body j ++ [.branch (decide (j + 1 < start + count))]) →
      Jloop ys m' tr'')
    (hdone : ∀ ys m' tr'', Inv m' ∧ tr'' = tr0 ++ doWhileLeak start count body → Jdone ys m' tr'') :
    wpGen ObsSem.ct Γ Q X (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (nx, _) =>
      .let_ (op2 (.cmp .ult i64 .bool rfl) (.var nx) (.imm (BitVec.ofNat 64 (start + count))))
        fun (more, _) => .jnz (.var more) (.jump Jloop (.var nx, .var a, .var b, .var c, .var d,
          .var e, .var f, .var g, .var h, ())) (.jump Jdone (.var a, .var b, .var c, .var d,
          .var e, .var f, .var g, .var h, ()))) m tr' := by
  let i := start + count - n; t_ct_unfold; subst hidx
  rw [bv64_add1_ult (i := i) (by omega) (BitVec.ofNat 64 (start + count)), bv64_toNat_ofNat_lt hbnd]
  have hstep := iterLeak_append_one start (count - n)
    (fun j => body j ++ [.branch (decide (j + 1 < start + count))])
  rw [show start + (count - n) = i by omega] at hstep
  have htr_next : tr' ++ [.branch (decide (i + 1 < start + count))] = tr0 ++
      iterLeak start (count - n + 1) (fun j => body j ++
        [.branch (decide (j + 1 < start + count))]) := by
    rw [htr, List.append_assoc, List.append_assoc tr0, hstep]
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hi_lt : i + 1 < start + count := of_decide_eq_true hlt
    have hsub : count - (start + count - (i + 1)) = count - n + 1 := by omega
    rw [bv64_ofNat_add_one]; exact ih (start + count - (i + 1)) _ _ _ (by omega) ⟨by omega,
      by omega, by rw [show start + count - (start + count - (i + 1)) = i + 1 by omega], hm,
      by rw [hsub]; exact htr_next⟩
  · have hcount : count - n + 1 = count := by have := of_decide_eq_false hge; omega
    rw [hcount] at htr_next; exact hdone _ _ _ ⟨hm, by simpa only [doWhileLeak] using htr_next⟩
public theorem sha512CompressW_ct (Γ : WpEnvG LeakTrace) {st blk kptr wk : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace}
    (hm : (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m)
    (hk : ∀ m', (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m' →
      Q () m' (tr ++ sha512CompressWLeak st blk kptr wk)) :
    Func.wpGen ObsSem.ct Γ sha512CompressWFn.body (st, blk, kptr, wk, ()) m tr Q X := by
  dsimp only [Func.wpGen, sha512CompressWFn, sha512CompressWLeak]; t_ct_unfold
  have hms : (region st 64 ⋆ (region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hl off (ho : off + 8 ≤ 64) :=
    loadVal_region_u64 (a := st) (len := 64) (off := off) ho (by decide) hms
  have l0 := hl 0 (by decide); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at l0
  have ⟨h0, hl0⟩ := l0; have ⟨h1, hl1⟩ := hl 8 (by decide)
  have ⟨h2, hl2⟩ := hl 16 (by decide); have ⟨h3, hl3⟩ := hl 24 (by decide)
  have ⟨h4, hl4⟩ := hl 32 (by decide); have ⟨h5, hl5⟩ := hl 40 (by decide)
  have ⟨h6, hl6⟩ := hl 48 (by decide); have ⟨h7, hl7⟩ := hl 56 (by decide)
  refine ⟨h0, hl0, h1, hl1, h2, hl2, h3, hl3, h4, hl4, h5, hl5, h6, hl6, h7, hl7, ?_⟩
  let body1 : Nat → LeakTrace := fun i => [.load i64 (blk + BitVec.ofNat 64 (8 * i)),
    .store i64 (wk + BitVec.ofNat 64 (8 * i)), .load i64 (kptr + BitVec.ofNat 64 (8 * i))]
  let body2 : Nat → LeakTrace := fun i => [.load i64 (wk + BitVec.ofNat 64 (8 * (i % 16))),
    .load i64 (wk + BitVec.ofNat 64 (8 * ((i + 1) % 16))), .load i64 (wk + BitVec.ofNat 64
      (8 * ((i + 9) % 16))), .load i64 (wk + BitVec.ofNat 64 (8 * ((i + 14) % 16))),
    .store i64 (wk + BitVec.ofNat 64 (8 * (i % 16))), .load i64 (kptr + BitVec.ofNat 64 (8 * i))]
  let tr0 := tr ++ loads8 st; let tr1 := tr0 ++ doWhileLeak 0 16 body1
  refine wpGen_ct_join_group (ts := [i64, i64, i64, i64, i64, i64, i64, i64]) (fun _ m' tr' =>
      (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m' ∧ tr' = tr1) ?_ ?_
  · rintro _ ⟨a'', b'', c'', d'', e'', f'', g'', h'', ⟨⟩⟩ m' tr' ⟨hm', htr'⟩
    subst htr'; t_ct_unfold
    refine wpGen_ct_join_group (ts := [i64, i64, i64, i64, i64, i64, i64, i64]) (fun _ m'' tr'' =>
        (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m'' ∧
        tr'' = tr1 ++ doWhileLeak 16 64 body2) ?_ ?_
    · rintro D ⟨a', b', c', d', e', f', g', h', ⟨⟩⟩ m'' tr'' ⟨hm'', htr''⟩; t_ct_unfold
      have s := store8_ct st (h0 + a') (h1 + b') (h2 + c') (h3 + d') (h4 + e') (h5 + f')
        (h6 + g') (h7 + h') (sep_cast hm'' (by ac_rfl) :
          (region st 64 ⋆ (region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R)) m'')
      have htr_fin : tr1 ++ doWhileLeak 16 64 body2 ++ [.store i64 st] ++ [.store i64 (st + 8)] ++
          [.store i64 (st + 16)] ++ [.store i64 (st + 24)] ++ [.store i64 (st + 32)] ++ [.store
          i64 (st + 40)] ++ [.store i64 (st + 48)] ++ [.store i64 (st + 56)] = tr ++
          sha512CompressWLeak st blk kptr wk := by
        dsimp only [tr1, tr0, sha512CompressWLeak, stores8]
        simp only [List.append_assoc, List.map_cons, List.map_nil]; rfl
      exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.1, htr'' ▸ htr_fin ▸ hk _ (sep_cast s.2.2.2.2.2.2.2.2 (by ac_rfl))⟩
    · intro Jdone2 hJdone2
      refine wpGen_ct_loop_group (fun n (idx, _, _, _, _, _, _, _, _, ()) m'' tr'' => 1 ≤ n ∧
          n ≤ 64 ∧ idx = BitVec.ofNat 64 (80 - n) ∧ (region st 64 ⋆ region blk 128 ⋆
            region kptr 640 ⋆ region wk 128 ⋆ R) m'' ∧ tr'' = tr1 ++ iterLeak 16 (64 - n) fun i =>
            body2 i ++ [.branch (decide (i + 1 < 80))]) ?_ ?_
      · intro J2 n (idx, a, b, c, d, e, f, g, h, ()) m'' tr'' ih ⟨hn1, hn64, hidx, hm'', htr''⟩
        t_ct_unfold; let i := 80 - n
        have hm16 k : 8 * ((i + k) % 16) + 8 ≤ 128 := by
          have := Nat.mod_lt (i + k) (by decide : 0 < 16); omega
        let hldW k := loadVal_region_u64 (a := wk) (len := 128) (off := 8 * ((i + k) % 16))
          (R := region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ R) (hm16 k) (by decide)
          (sep_cast hm'' (by ac_rfl))
        have hr0 : (BitVec.ofNat 64 i &&& (15 : BitVec 64)) <<< (BitVec.toNat (3 : BitVec 64) % 64)
            = BitVec.ofNat 64 (8 * (i % 16)) := by simpa using bv64_ring_mod16 i 0
        rw [hidx, hr0]; have ⟨w0, hw0⟩ : ∃ v, loadVal m'' i64 (wk + BitVec.ofNat 64 (8 * (i % 16)))
          = some v := by simpa only [Nat.add_zero] using hldW 0
        rw [show (80 - n : Nat) = i from rfl, bv64_ring_mod16 i 1, show (1 : BitVec 64).toNat = 1
          from rfl]; have ⟨w1, hw1⟩ := hldW 1
        rw [bv64_ring_mod16 i 9, show (9 : BitVec 64).toNat = 9 from rfl]; have ⟨w9, hw9⟩ := hldW 9
        rw [bv64_ring_mod16 i 14, show (14 : BitVec 64).toNat = 14 from rfl]
        have ⟨w14, hw14⟩ := hldW 14
        let wnew := w0 + (w1.rotateRight 1 ^^^ w1.rotateRight 8 ^^^ (w1 >>> 7)) + w9 +
          (w14.rotateRight 19 ^^^ w14.rotateRight 61 ^^^ (w14 >>> 6))
        have hst := store_region_u64 wnew (a := wk) (len := 128) (off := 8 * (i % 16)) (R := region
          st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ R) (hm16 0) (by decide) (sep_cast hm'' (by
          ac_rfl))
        rw [bv64_shl3_eq]; have ⟨kt, hkt⟩ := loadVal_region_u64 (a := kptr) (len := 640) (off := 8
          * i) (R := region st 64 ⋆ region blk 128 ⋆ region wk 128 ⋆ R) (by omega) (by decide)
          (sep_cast hst.2 (by ac_rfl))
        refine ⟨w0, hw0, w1, hw1, w9, hw9, w14, hw14, hst.1, kt, hkt,
          wpGen_ct_round1K _ _ _ _ _ _ _ _ kt wnew _ fun _ _ _ _ _ _ _ _ => ?_⟩
        exact wpGen_ct_doWhile8_step (start := 16) (count := 64) (body := body2) (Inv := region st
          64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) hn1 hn64 (by decide) rfl
          (sep_cast hst.2 (by ac_rfl)) (by rw [htr'']; simp only [body2, List.append_assoc]; rfl)
          ih hJdone2
      · intro J2 hJ2; t_ct_unfold; exact hJ2 64 (16#64, _, _, _, _, _, _, _, _, ()) m' tr1
          ⟨by decide, Nat.le_refl _, rfl, hm', by simp [iterLeak]⟩
  · intro Jdone1 hJdone1
    refine wpGen_ct_loop_group (fun n (idx, _, _, _, _, _, _, _, _, ()) m' tr' => 1 ≤ n ∧ n ≤ 16
        ∧ idx = BitVec.ofNat 64 (16 - n) ∧ (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆
          region wk 128 ⋆ R) m' ∧ tr' = tr0 ++ iterLeak 0 (16 - n) fun i => body1 i ++ [.branch
          (decide (i + 1 < 16))]) ?_ ?_
    · intro J1 n (idx, a, b, c, d, e, f, g, h, ()) m' tr' ih ⟨hn1, hn16, hidx, hm', htr'⟩
      t_ct_unfold; let i := 16 - n; rw [hidx, bv64_shl3_eq]
      have ⟨rv, hrv⟩ := loadVal_region_u64 (a := blk) (len := 128) (off := 8 * i) (R := region st
        64 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) (by omega) (by decide) (sep_cast hm' (by ac_rfl))
      have hst := store_region_u64 (bswapBits rv) (a := wk) (len := 128) (off := 8 * i) (R :=
        region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ R) (by omega) (by decide) (sep_cast hm'
        (by ac_rfl))
      have ⟨kt, hkt⟩ := loadVal_region_u64 (a := kptr) (len := 640) (off := 8 * i) (R := region st
        64 ⋆ region blk 128 ⋆ region wk 128 ⋆ R) (by omega) (by decide) (sep_cast hst.2 (by ac_rfl))
      refine ⟨rv, hrv, hst.1, kt, hkt,
        wpGen_ct_round1K _ _ _ _ _ _ _ _ kt _ _ fun _ _ _ _ _ _ _ _ => ?_⟩
      exact wpGen_ct_doWhile8_step (start := 0) (count := 16) (body := body1) (Inv := region st 64
        ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) hn1 hn16 (by decide) rfl
        (sep_cast hst.2 (by ac_rfl)) (by rw [htr']; simp only [body1, List.append_assoc]; rfl) ih
        hJdone1
    · intro J1 hJ1; t_ct_unfold; refine hJ1 16 (0#64, _, _, _, _, _, _, _, _, ()) m _ ⟨by decide,
        Nat.le_refl _, by simp, hm, by simp [tr0, loads8, iterLeak, List.append_assoc,
        BitVec.ofNat_eq_ofNat]⟩
private theorem region_slice (a : BitVec 64) {off slice len : Nat} (h1 : off + slice ≤ len)
    (h2 : len ≤ 2 ^ 64) : region a len = (region a off ⋆ region (a + BitVec.ofNat 64 off) slice ⋆
      region (a + BitVec.ofNat 64 (off + slice)) (len - (off + slice))) := by
  have hs1 : region a (off + (len - off)) =
      region a off ⋆ region (a + BitVec.ofNat 64 off) (len - off) := region_split (by omega)
  have hs2 : region (a + BitVec.ofNat 64 off) (slice + (len - (off + slice))) = region (a +
      BitVec.ofNat 64 off) slice ⋆ region (a + BitVec.ofNat 64 (off + slice))
      (len - (off + slice)) := by
    rw [region_split (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show off + (len - off) = len by omega] at hs1
  rw [show slice + (len - (off + slice)) = len - off by omega] at hs2
  rw [hs1, hs2, ← sep_assoc]

@[expose] public def sha512CompressBlocksLeak (st data n kptr wk : BitVec 64) : LeakTrace :=
  forLeak n.toNat fun i => [.call "sha512_compress_w"] ++ sha512CompressWLeak st (data +
    BitVec.ofNat 64 (128 * i)) kptr wk
@[expose] public def sha512FinalizeTailLeak (st tail len kptr wk : BitVec 64) : LeakTrace :=
  let blk := wk + 128
  forLeak 16 (fun i => [.store i64 (blk + BitVec.ofNat 64 (8 * i))]) ++
  forLeak len.toNat (fun i => [.load i8 (tail + BitVec.ofNat 64 i), .store i8 (blk + BitVec.ofNat
    64 i)]) ++ [.store i8 (blk + len)] ++ (if len.toNat < 112 then [.branch true, .store i64 (blk +
      112), .store i64 (blk + 120), .call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk
  else [.branch false, .call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk ++ forLeak
    14 (fun i => [.store i64 (blk + BitVec.ofNat 64 (8 * i))]) ++ [.store i64 (blk + 112), .store
    i64 (blk + 120), .call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk)
@[expose] public def sha512HashKLeak (out msg mlen kptr wk : BitVec 64) : LeakTrace :=
  if mlen.toNat < maxMsgBytes then [.branch false, .call "sha512_init_iv"] ++ sha512InitIvLeak wk
    ++ [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak wk msg (mlen >>> (7 : BitVec
    64)) kptr (wk + 64) ++ [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak wk (msg +
    (mlen &&& ~~~(127 : BitVec 64))) (mlen &&& (127 : BitVec 64)) kptr (wk + 64) ++ [.call
    "sha512_store_be"] ++ sha512StoreBeLeak out wk
  else [.branch true]
@[expose] public def sha512HashLeak (out msg mlen wk : BitVec 64) : LeakTrace :=
  if mlen.toNat < maxMsgBytes then [.branch false, .call "sha512_init_k"] ++ sha512InitKLeak wk ++
    [.call "sha512_hash_k"] ++ sha512HashKLeak out msg mlen wk (wk + 640) else [.branch true]
@[expose] public def hmacSha512Leak (out key klen msg mlen wk : BitVec 64) : LeakTrace :=
  if klen.toNat < maxMsgBytes then
    if mlen.toNat < maxMsgBytes then
      [.branch false, .branch false, .call "sha512_init_k"] ++ sha512InitKLeak wk ++
      forLeak 16 (fun i => [.store i64 ((wk + 960) + BitVec.ofNat 64 (8 * i))]) ++
      (if 128 < klen.toNat then [.branch true, .call "sha512_hash_k"] ++
          sha512HashKLeak (wk + 960) key klen wk (wk + 640)
      else [.branch false] ++ forLeak klen.toNat fun i =>
          [.load i8 (key + BitVec.ofNat 64 i), .store i8 ((wk + 960) + BitVec.ofNat 64 i)]) ++
      forLeak 16 (fun i => [.load i64 ((wk + 960) + BitVec.ofNat 64 (8 * i)),
         .store i64 ((wk + 832) + BitVec.ofNat 64 (8 * i))]) ++
      [.call "sha512_init_iv"] ++ sha512InitIvLeak (wk + 640) ++ [.call "sha512_compress_w"] ++
      sha512CompressWLeak (wk + 640) (wk + 832) wk (wk + 704) ++
      [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak (wk + 640) msg
        (mlen >>> (7 : BitVec 64)) wk (wk + 704) ++ [.call "sha512_finalize_tail"] ++
      sha512FinalizeTailLeak (wk + 640) (msg + (mlen &&& ~~~(127 : BitVec 64)))
        (mlen &&& (127 : BitVec 64)) wk (wk + 704) ++ [.call "sha512_store_be"] ++
      sha512StoreBeLeak (wk + 1088) (wk + 640) ++ forLeak 16 (fun i =>
        [.load i64 ((wk + 960) + BitVec.ofNat 64 (8 * i)),
         .store i64 ((wk + 832) + BitVec.ofNat 64 (8 * i))]) ++
      [.call "sha512_init_iv"] ++ sha512InitIvLeak (wk + 640) ++ [.call "sha512_compress_w"] ++
      sha512CompressWLeak (wk + 640) (wk + 832) wk (wk + 704) ++ [.call "sha512_finalize_tail"] ++
      sha512FinalizeTailLeak (wk + 640) (wk + 1088) 64 wk (wk + 704) ++
      [.call "sha512_store_be"] ++ sha512StoreBeLeak out (wk + 640)
    else [.branch false, .branch true]
  else [.branch true]
@[expose] public def hkdfExtractSha512Leak (prk salt slen ikm ilen wk : BitVec 64) : LeakTrace :=
  [.call "hmac_sha512"] ++ hmacSha512Leak prk salt slen ikm ilen wk
public abbrev ctSpec (P : Mem 64 → Prop) (l : LeakTrace) :
    PostG LeakTrace [] → Mem 64 → LeakTrace → Prop :=
  fun Q m tr => ∃ R, (P ⋆ R) m ∧ ∀ m', (P ⋆ R) m' → Q () m' (tr ++ l)
public abbrev ctSpecCond (cond : Prop) [Decidable cond] (P : Mem 64 → Prop) (l : LeakTrace) :
    PostG LeakTrace [i64] → Mem 64 → LeakTrace → Prop := fun Q m tr => if cond then ∃ R, (P ⋆ R) m ∧
  ∀ m', (P ⋆ R) m' → Q (1#64, ()) m' (tr ++ l) else Q (0#64, ()) m (tr ++ l)
@[expose] public def sha512InitKCtSpec : SpecG LeakTrace [i64] [] := fun (kptr, ()) m tr Q _ =>
  ctSpec (region kptr 640) (sha512InitKLeak kptr) Q m tr
@[expose] public def sha512InitIvCtSpec : SpecG LeakTrace [i64] [] := fun (st, ()) m tr Q _ =>
  ctSpec (region st 64) (sha512InitIvLeak st) Q m tr
@[expose] public def sha512StoreBeCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (out, st, ()) m tr Q _ => ctSpec (region out 64 ⋆ region st 64) (sha512StoreBeLeak out st)
    Q m tr
@[expose] public def sha512CompressWCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] :=
  fun (st, blk, kptr, wk, ()) m tr Q _ => ctSpec (region st 64 ⋆ region blk 128 ⋆ region kptr 640
    ⋆ region wk 128) (sha512CompressWLeak st blk kptr wk) Q m tr
@[expose] public def sha512CompressCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (st, blk, wk, ()) m tr Q _ => ctSpec (region st 64 ⋆ region blk 128 ⋆ region wk
    compressWorkBytes) (sha512CompressLeak st blk wk) Q m tr
@[expose] public def sha512CompressBlocksCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [] :=
  fun (st, data, nBlocks, kptr, wk, ()) m tr Q _ => ∃ dataLen R, 128 * nBlocks.toNat ≤ dataLen ∧
    dataLen ≤ 2 ^ 64 ∧ (region st 64 ⋆ region data dataLen ⋆ region kptr 640 ⋆ region wk 128 ⋆
    R) m ∧ ∀ m', (region st 64 ⋆ region data dataLen ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m' →
    Q () m' (tr ++ sha512CompressBlocksLeak st data nBlocks kptr wk)
@[expose] public def sha512FinalizeTailCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [] :=
  fun (st, tail, len, _tot, kptr, wk, ()) m tr Q _ => ∃ tailLen R, len.toNat ≤ tailLen ∧
    len.toNat < 128 ∧ tailLen ≤ 2 ^ 64 ∧ (region st 64 ⋆ region tail tailLen ⋆ region kptr 640 ⋆
    region wk finalizeWorkBytes ⋆ R) m ∧ ∀ m', (region st 64 ⋆ region tail tailLen ⋆ region kptr
    640 ⋆ region wk finalizeWorkBytes ⋆ R) m' → Q () m' (tr ++ sha512FinalizeTailLeak st tail len
    kptr wk)
@[expose] public def sha512HashKCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, kptr, wk, ()) m tr Q _ => ctSpecCond (mlen.toNat < maxMsgBytes) (region
    out 64 ⋆ region msg mlen.toNat ⋆ region kptr 640 ⋆ region wk hashKWorkBytes)
    (sha512HashKLeak out msg mlen kptr wk) Q m tr
@[expose] public def sha512HashCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, wk, ()) m tr Q _ => ctSpecCond (mlen.toNat < maxMsgBytes) (region out 64 ⋆
    region msg mlen.toNat ⋆ region wk hashWorkBytes) (sha512HashLeak out msg mlen wk) Q m tr
@[expose] public def hmacSha512CtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, wk, ()) m tr Q _ => ctSpecCond (klen.toNat < maxMsgBytes ∧
    mlen.toNat < maxMsgBytes) (region out 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
    region wk hmacWorkBytes) (hmacSha512Leak out key klen msg mlen wk) Q m tr
@[expose] public def hkdfExtractSha512CtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (prk, salt, slen, ikm, ilen, wk, ()) m tr Q _ => ctSpecCond (slen.toNat < maxMsgBytes ∧
    ilen.toNat < maxMsgBytes) (region prk 64 ⋆ region salt slen.toNat ⋆ region ikm ilen.toNat ⋆
    region wk hmacWorkBytes) (hkdfExtractSha512Leak prk salt slen ikm ilen wk) Q m tr
@[expose] public def sha512CtEnv : WpEnvG LeakTrace where
  call f as bs := match f, as, bs with
    | "sha512_init_k", [Ty.bits 64], [] => sha512InitKCtSpec
    | "sha512_init_iv", [Ty.bits 64], [] => sha512InitIvCtSpec
    | "sha512_store_be", [Ty.bits 64, Ty.bits 64], [] => sha512StoreBeCtSpec
    | "sha512_compress_w", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CompressWCtSpec
    | "sha512_compress", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [] => sha512CompressCtSpec
    | "sha512_compress_blocks",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CompressBlocksCtSpec
    | "sha512_finalize_tail",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512FinalizeTailCtSpec
    | "sha512_hash_k", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64] => sha512HashKCtSpec
    | "sha512_hash", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        sha512HashCtSpec
    | "hmac_sha512", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64] => hmacSha512CtSpec
    | "hkdf_extract_sha512",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        hkdfExtractSha512CtSpec
    | _, _, _ => fun _ _ _ _ _ => False
private theorem ctSpec_call {rs as : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {f : Sym} {args : Tup (Arg Val) as} {k : Expr Val (ContG LeakTrace) rs} {P R : Mem 64 → Prop}
    {l : LeakTrace} {m : Mem 64} {tr : LeakTrace} (hhas : ∀ Q0 X0, ctSpec P l Q0 m (tr ++
      [.call f]) → sha512CtEnv.call f as [] (vals args) m (tr ++ [.call f]) Q0 X0) (hm : (P ⋆ R)
      m) (hk : ∀ m', (P ⋆ R) m' → wpGen ObsSem.ct sha512CtEnv Q X k m' ((tr ++ [.call f]) ++ l)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := as) (bs := []) f args fun _ => k) m tr :=
  ⟨fun _ m' tr' => (P ⋆ R) m' ∧ tr' = (tr ++ [.call f]) ++ l, fun _ _ _ _ _ => False,
    hhas _ _ ⟨R, hm, fun _ hm' => ⟨hm', rfl⟩⟩, fun _ m' _ ⟨hm', htr'⟩ => htr' ▸ hk m' hm',
    fun _ _ _ _ _ hf => False.elim hf⟩
private theorem ctInitK_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (kptr : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hm : (region kptr 640 ⋆ R) m) (hk : ∀ m', (region kptr 640 ⋆ R) m' → wpGen
      ObsSem.ct sha512CtEnv Q X k m' (tr ++ [.call "sha512_init_k"] ++ sha512InitKLeak kptr)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64]) (bs := []) "sha512_init_k" (.var kptr, ())
      fun _ => k) m tr :=
  ctSpec_call (P := region kptr 640) (R := R) (fun _ _ h => by
    simpa [sha512CtEnv, sha512InitKCtSpec, vals, Arg.val] using h) hm fun m' hm' => by
    simpa only [List.append_assoc] using hk m' hm'
private theorem ctInitIv_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (st : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hm : (region st 64 ⋆ R) m) (hk : ∀ m', (region st 64 ⋆ R) m' → wpGen
      ObsSem.ct sha512CtEnv Q X k m' (tr ++ [.call "sha512_init_iv"] ++ sha512InitIvLeak st)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64]) (bs := []) "sha512_init_iv" (.var st, ())
      fun _ => k) m tr :=
  ctSpec_call (P := region st 64) (R := R) (fun _ _ h => by
    simpa [sha512CtEnv, sha512InitIvCtSpec, vals, Arg.val] using h) hm fun m' hm' => by
    simpa only [List.append_assoc] using hk m' hm'
private theorem ctCompressW_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (st blk kptr wk : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs}
    {m : Mem 64} {tr : LeakTrace} (hm : (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆
      region wk 128 ⋆ R) m) (hk : ∀ m', (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆
        region wk 128 ⋆ R) m' → wpGen ObsSem.ct sha512CtEnv Q X k m'
      (tr ++ [.call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64, i64, i64, i64]) (bs := [])
      "sha512_compress_w" (.var st, .var blk, .var kptr, .var wk, ()) fun _ => k) m tr :=
  ctSpec_call (P := region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128) (R := R)
    (fun _ _ h => by simpa [sha512CtEnv, sha512CompressWCtSpec, vals, Arg.val] using h) hm
    fun m' hm' => by simpa only [List.append_assoc] using hk m' hm'
private theorem ctStoreBe_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (out st : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hm : (region out 64 ⋆ region st 64 ⋆ R) m) (hk : ∀ m', (region out 64 ⋆
      region st 64 ⋆ R) m' → wpGen ObsSem.ct sha512CtEnv Q X k m'
      (tr ++ [.call "sha512_store_be"] ++ sha512StoreBeLeak out st)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64, i64]) (bs := []) "sha512_store_be"
      (.var out, .var st, ()) fun _ => k) m tr :=
  ctSpec_call (P := region out 64 ⋆ region st 64) (R := R) (fun _ _ h => by
    simpa [sha512CtEnv, sha512StoreBeCtSpec, vals, Arg.val] using h) hm fun m' hm' => by
    simpa only [List.append_assoc] using hk m' hm'
public theorem sha512Compress_ct :
    ∀ xs m tr Q X, sha512CompressCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv sha512CompressFn.body xs m tr Q X := by
  rintro ⟨st, blk, wk, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩; dsimp only [Func.wpGen, sha512CompressFn]
  have hm1 := sep_region_split (a := wk) (n1 := 640) (n2 := 128) (by decide)
    (sep_cast hm (by ac_rfl) : (region wk (640 + 128) ⋆ (region st 64 ⋆ region blk 128 ⋆ R)) m)
  rw [show BitVec.ofNat 64 640 = (640 : BitVec 64) from rfl] at hm1
  refine ctInitK_call wk (region (wk + 640) 128 ⋆ region st 64 ⋆ region blk 128 ⋆ R)
    (sep_cast hm1 (by ac_rfl)) fun m1 hm1 => by
    t_ct_unfold; refine ctCompressW_call st blk wk (wk + 640) R (sep_cast hm1 (by ac_rfl))
      fun m2 hm2 => by
        t_ct_unfold; have hmg := sep_region_merge (a := wk) (n1 := 640) (n2 := 128) (by decide)
          (sep_cast hm2 (by ac_rfl) : (region wk 640 ⋆ region (wk + 640) 128 ⋆
            (region st 64 ⋆ region blk 128 ⋆ R)) m2)
        simpa [sha512CompressLeak, List.append_assoc] using hQ m2 (sep_cast hmg (by ac_rfl))
public theorem sha512CompressBlocks_ct :
    ∀ xs m tr Q X, sha512CompressBlocksCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv sha512CompressBlocksFn.body xs m tr Q X := by
  rintro ⟨st, data, nBlocks, kptr, wk, ⟨⟩⟩ m tr Q X ⟨dataLen, R, hfit, hdle, hm, hQ⟩
  dsimp only [Func.wpGen, sha512CompressBlocksFn, sha512CompressBlocksLeak]
  let body : Nat → LeakTrace := fun i => [.call "sha512_compress_w"] ++
    sha512CompressWLeak st (data + BitVec.ofNat 64 (128 * i)) kptr wk
  refine wpGen_ct_join_group (ts := []) (fun _ m' tr' => (region st 64 ⋆ region data dataLen ⋆
      region kptr 640 ⋆ region wk 128 ⋆ R) m' ∧ tr' = tr ++ forLeak nBlocks.toNat body)
    (fun _ _ m' tr' ⟨hm', htr'⟩ => by t_ct_unfold; exact htr' ▸ hQ m' hm')
    fun Jdone hJdone => by
      refine wpGen_ct_loop_group (fun n (idx, ptr, ()) m' tr' => n ≤ nBlocks.toNat ∧
          idx = BitVec.ofNat 64 (nBlocks.toNat - n) ∧ ptr = data + BitVec.ofNat 64
            (128 * (nBlocks.toNat - n)) ∧ (region st 64 ⋆ region data dataLen ⋆ region kptr 640 ⋆
            region wk 128 ⋆ R) m' ∧ tr' = tr ++ iterLeak 0 (nBlocks.toNat - n) fun i =>
            [.branch true] ++ body i) ?_ ?_
      · intro J n (idx, ptr, ()) m' tr' ih ⟨hn, hidx, hptr, hm', htr'⟩
        t_ct_unfold; dsimp only [CmpOp.evalBits]; let i := nBlocks.toNat - n
        have hult := bv64_ult_iff (i := i) (c := nBlocks) (by omega); rw [← hidx] at hult
        refine ⟨fun hc => ?_, fun hc => ?_⟩
        · have hi := hult.1 hc; have hsp := hm'
          rw [region_slice data (off := 128 * i) (slice := 128) (len := dataLen) (by omega) hdle]
            at hsp; rw [hc]; rw [← hptr] at hsp
          refine ctCompressW_call st ptr kptr wk (region data (128 * i) ⋆
              region (data + BitVec.ofNat 64 (128 * i + 128)) (dataLen - (128 * i + 128)) ⋆ R)
            (sep_cast hsp (by ac_rfl)) fun m1 hm1 => by
            rw [hptr, show nBlocks.toNat - n = i from rfl] at hm1
            have hum : (region st 64 ⋆ (region data (128 * i) ⋆
                region (data + BitVec.ofNat 64 (128 * i)) 128 ⋆
                region (data + BitVec.ofNat 64 (128 * i + 128)) (dataLen - (128 * i + 128))) ⋆
                region kptr 640 ⋆ region wk 128 ⋆ R) m1 := sep_cast hm1 (by ac_rfl)
            rw [← region_slice data (off := 128 * i) (slice := 128) (len := dataLen)
              (by omega) hdle] at hum; t_ct_unfold
            have hsub : nBlocks.toNat - (nBlocks.toNat - (i + 1)) = i + 1 := by omega
            refine ih (nBlocks.toNat - (i + 1)) _ _ _ (by omega) ⟨by omega,
              by rw [hsub, hidx, bv64_ofNat_add_one],
              by rw [hsub, hptr, BitVec.add_assoc, show (128 : BitVec 64) = BitVec.ofNat 64 128 from
                  rfl, ← BitVec.ofNat_add, show 128 * i + 128 = 128 * (i + 1) by omega],
              hum, by rw [hsub, htr', hptr]; simpa only [body, List.append_assoc] using
                trace_loop_step tr i body⟩
        · have := hult.2 hc; have heq : i = nBlocks.toNat := by omega
          rw [hc]; refine hJdone () _ _ ⟨hm', ?_⟩; simp [htr', i, heq, forLeak, List.append_assoc]
      · intro J hJ; t_ct_unfold; exact hJ nBlocks.toNat (0#64, data, ()) m tr
          ⟨Nat.le_refl _, by simp, by simp [Nat.sub_self], hm, by simp [iterLeak]⟩
private theorem sha512FinalizeTail_ct_emit {st tail kptr wk vhi vlo p112 p120 : Val i64}
    {tailLen : Nat} {R : Mem 64 → Prop} {m : Mem 64} {trPfx : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} (hp112 : p112 = (wk + 128 : BitVec 64) + 112) (hp120 : p120 = (wk +
      128 : BitVec 64) + 120) (hm : (region (wk + 128) 128 ⋆ (region st 64 ⋆ region tail tailLen ⋆
      region kptr 640 ⋆ region wk 128 ⋆ R)) m) (htr : ∀ m', (region st 64 ⋆ region tail tailLen ⋆
      region kptr 640 ⋆ region wk finalizeWorkBytes ⋆ R) m' → Q () m' (trPfx ++ [.store i64 ((wk +
      128) + 112), .store i64 ((wk + 128) + 120), .call "sha512_compress_w"] ++
      sha512CompressWLeak st (wk + 128) kptr wk)) : wpGen ObsSem.ct sha512CtEnv Q X (.store (t :=
      i64) (.var vhi) (.var p112) (.store (t := i64) (.var vlo) (.var p120) (.call (as := [i64,
      i64, i64, i64]) (bs := []) "sha512_compress_w" (.var st, .var (wk + 128), .var kptr, .var wk,
      ()) fun _ => .ret ()))) m trPfx := by
  subst hp112 hp120; t_ct_unfold
  have h112 := store_region_u64 vhi (a := wk + 128) (len := 128) (off := 112) (R := region tail
    tailLen ⋆ region st 64 ⋆ region wk 128 ⋆ region kptr 640 ⋆ R) (by decide) (by decide)
    (sep_cast hm (by ac_rfl))
  have h120 := store_region_u64 vlo (a := wk + 128) (len := 128) (off := 120) (R := region tail
    tailLen ⋆ region st 64 ⋆ region wk 128 ⋆ region kptr 640 ⋆ R) (by decide) (by decide) h112.2
  refine ⟨h112.1, h120.1, ctCompressW_call st (wk + 128) kptr wk (region tail tailLen ⋆ R)
    (sep_cast h120.2 (by ac_rfl)) fun m' hm' => by
      t_ct_unfold; have hmg := sep_region_merge (a := wk) (n1 := 128) (n2 := 128) (by decide)
        (sep_cast hm' (by ac_rfl) : (region wk 128 ⋆ region (wk + 128) 128 ⋆
          (region st 64 ⋆ region tail tailLen ⋆ region kptr 640 ⋆ R)) m')
      simpa [List.append_assoc] using htr m' (sep_cast hmg (by ac_rfl))⟩
public theorem sha512FinalizeTail_ct :
    ∀ xs m tr Q X, sha512FinalizeTailCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv sha512FinalizeTailFn.body xs m tr Q X := by
  rintro ⟨st, tail, len, tot, kptr, wk, ⟨⟩⟩ m tr Q X ⟨tailLen, R, hfit, hlen128, htlen, hm, hQ⟩
  dsimp only [Func.wpGen, sha512FinalizeTailFn, sha512FinalizeTailLeak]; t_ct_unfold; have hm0 := hm
  rw [show finalizeWorkBytes = 128 + 128 from rfl, region_split (by decide),
    show BitVec.ofNat 64 128 = (128 : BitVec 64) from rfl] at hm0
  refine wpGen_ct_zeroU64 (wk + 128) 16#64 (len := 128) (R := region st 64 ⋆ region tail tailLen ⋆
      region kptr 640 ⋆ region wk 128 ⋆ R) (by decide) (by decide) (sep_cast hm0 (by ac_rfl))
    fun m1 hm1 => wpGen_ct_copyBytes (wk + 128) tail len (dlen := 128) (slen := tailLen)
      (R := region st 64 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) (by omega) hfit (by decide) htlen
      (sep_cast hm1 (by ac_rfl)) fun m2 hm2 => by
    t_ct_unfold
    have hst80 := store_region_u8 (128 : BitVec 8) (a := wk + 128) (len := 128) (i := len.toNat)
      (R := region tail tailLen ⋆ region st 64 ⋆ region wk 128 ⋆ region kptr 640 ⋆ R) hlen128
      (by decide) (sep_cast hm2 (by ac_rfl))
    rw [BitVec.ofNat_toNat] at hst80
    have hult := bv64_ult_const (x := len) (c := 112) (by decide); dsimp only [CmpOp.evalBits]
    refine ⟨hst80.1, fun hlt => ?_, fun hge => ?_⟩
    · have hlt112 := hult.1 hlt; have hlt' : len.ult 112#64 = true := hlt
      exact sha512FinalizeTail_ct_emit (tail := tail) (tailLen := tailLen) (R := R) rfl rfl
        (sep_cast hst80.2 (by ac_rfl)) fun m' hm' => by
          simpa [sha512FinalizeTailLeak, hlt', hlt112, List.append_assoc] using hQ m' hm'
    · have hge112 : ¬ len.toNat < 112 := by have := hult.2 hge; omega
      have hge' : len.ult 112#64 = false := hge
      refine ctCompressW_call st (wk + 128) kptr wk (region tail tailLen ⋆ R) (sep_cast hst80.2
        (by ac_rfl)) fun m3 hm3 => wpGen_ct_zeroU64 (wk + 128) 14#64 (len := 128) (R := region st
        64 ⋆ region tail tailLen ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) (by decide) (by decide)
        (sep_cast hm3 (by ac_rfl)) fun m4 hm4 => sha512FinalizeTail_ct_emit (tail := tail)
          (tailLen := tailLen) (R := R) rfl rfl (sep_cast hm4 (by ac_rfl)) fun m' hm' => by
            simpa [sha512FinalizeTailLeak, hge112, hge', List.append_assoc] using hQ m' hm'
private theorem wpGen_ct_stream_steps {st wk256 out msg mlen kptr : BitVec 64}
    (add128 : Bool) {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) [i64]} {m : Mem 64}
    {tr : LeakTrace} (Q : PostG LeakTrace [i64]) (X : XPostG LeakTrace)
    (_hmok : mlen.toNat < maxMsgBytes) (hm : (region wk256 256 ⋆ region out 64 ⋆ region st 64 ⋆
      region msg mlen.toNat ⋆ region kptr 640 ⋆ R) m) (hk : ∀ m', (region out 64 ⋆
      region msg mlen.toNat ⋆ region kptr 640 ⋆ region st 64 ⋆ region wk256 256 ⋆ R) m' →
        wpGen ObsSem.ct sha512CtEnv Q X k m' (tr ++ [.call "sha512_compress_blocks"] ++
          sha512CompressBlocksLeak st msg (mlen >>> (7 : BitVec 64)) kptr wk256 ++
          [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak st
            (msg + (mlen &&& ~~~(127 : BitVec 64))) (mlen &&& (127 : BitVec 64)) kptr wk256 ++
          [.call "sha512_store_be"] ++ sha512StoreBeLeak out st)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call "sha512_compress_blocks" (as := [i64, i64, i64, i64,
        i64]) (bs := []) (.var st, .var msg, .var (mlen >>> (BitVec.toNat (7 : BitVec 64) % 64)),
        .var kptr, .var wk256, ()) fun _ => .let_ (op2 (.add i64) (.var msg)
        (.var (mlen &&& ~~~(127 : BitVec 64)))) fun (tailp, _) => (
          let callFin := fun tot =>
            Expr.call "sha512_finalize_tail" (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
              (.var st, .var tailp, .var (mlen &&& (127 : BitVec 64)), .var tot, .var kptr,
                .var wk256, ()) fun _ => Expr.call "sha512_store_be" (as := [i64, i64]) (bs := [])
                (.var out, .var st, ()) fun _ => k
          cond add128 (Expr.let_ (op2 (.add i64) (.var mlen) (.imm 128)) fun (tot, _) =>
            callFin tot) (callFin mlen))) m tr := by
  have ⟨hq, hrem, hal⟩ := bv64_stream_split mlen
  have hmul : 128 * (mlen >>> (7 : BitVec 64)).toNat ≤ mlen.toNat := by
    rw [show mlen >>> (7 : BitVec 64) = mlen >>> (7 : Nat) from rfl, hq]; exact Nat.mul_div_le _ _
  have hsp_w := hm
  rw [show (256 : Nat) = 128 + 128 from rfl, region_split (by decide),
    show BitVec.ofNat 64 128 = (128 : BitVec 64) from rfl] at hsp_w
  refine wpGen_ct_call_has (fun _ m1 tr1 => (region st 64 ⋆ region msg mlen.toNat ⋆
      region kptr 640 ⋆ region wk256 128 ⋆ (region (wk256 + 128) 128 ⋆ region out 64 ⋆ R)) m1 ∧
      tr1 = tr ++ [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak st msg
        (mlen >>> (7 : BitVec 64)) kptr wk256) ?_ ?_
  · t_ct_unfold
    refine ⟨mlen.toNat, region (wk256 + 128) 128 ⋆ region out 64 ⋆ R, hmul, Nat.le_of_lt mlen.isLt,
      sep_cast hsp_w (by ac_rfl), fun m1 hm1 => ⟨hm1, ?_⟩⟩
    rw [show mlen >>> (BitVec.toNat (7 : BitVec 64) % 64) = mlen >>> (7 : BitVec 64) from rfl]
  · rintro ⟨⟩ m1 tr1 ⟨hm1, rfl⟩; t_ct_unfold
    have hmg_w : (region out 64 ⋆ region st 64 ⋆ (region wk256 128 ⋆ region
        (wk256 + BitVec.ofNat 64 128) 128) ⋆ region msg mlen.toNat ⋆ region kptr 640 ⋆ R) m1 :=
      sep_cast hm1 (by ac_rfl)
    rw [← region_split (by decide), show (128 : Nat) + 128 = 256 from rfl] at hmg_w
    have hfin (tot : BitVec 64) : wpGen ObsSem.ct sha512CtEnv Q X (.call "sha512_finalize_tail"
        (as := [i64, i64, i64, i64, i64, i64]) (bs := []) (.var st, .var (msg + (mlen &&& ~~~(127 :
          BitVec 64))), .var (mlen &&& (127 : BitVec 64)), .var tot, .var kptr, .var wk256, ())
          fun _ => .call "sha512_store_be" (as := [i64, i64]) (bs := []) (.var out, .var st, ())
            fun _ => k) m1 (tr ++ [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak st
          msg (mlen >>> (7 : BitVec 64)) kptr wk256) := by
      have hdiv : 128 * (mlen.toNat / 128) + mlen.toNat % 128 = mlen.toNat := Nat.div_add_mod _ _
      have hsp_t := hmg_w
      rw [show mlen.toNat = 128 * (mlen.toNat / 128) + mlen.toNat % 128 from hdiv.symm,
        region_split (by omega)] at hsp_t
      refine wpGen_ct_call_has (fun _ m2 tr2 => (region st 64 ⋆ region (msg + BitVec.ofNat 64
          (128 * (mlen.toNat / 128))) (mlen.toNat % 128) ⋆ region kptr 640 ⋆ region wk256 256 ⋆
          (region msg (128 * (mlen.toNat / 128)) ⋆ region out 64 ⋆ R)) m2 ∧ tr2 = tr ++
          [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak st msg (mlen >>>
          (7 : BitVec 64)) kptr wk256 ++ [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak st
          (msg + (mlen &&& ~~~(127 : BitVec 64))) (mlen &&& (127 : BitVec 64)) kptr wk256) ?_ ?_
      · simp only [sha512CtEnv, sha512FinalizeTailCtSpec, vals, Arg.val]
        refine ⟨mlen.toNat % 128, region msg (128 * (mlen.toNat / 128)) ⋆ region out 64 ⋆ R,
          by rw [hrem]; exact Nat.le_refl _, by rw [hrem]; exact Nat.mod_lt _ (by decide), by omega,
          ?_, fun m2 hm2 => ⟨hal ▸ hm2, by simp⟩⟩
        rw [hal, show finalizeWorkBytes = 256 from rfl]; exact sep_cast hsp_t (by ac_rfl)
      · rintro ⟨⟩ m2 tr2 ⟨hm2, rfl⟩
        have hmg_m : (region out 64 ⋆ region st 64 ⋆ region wk256 256 ⋆ (region msg (128 *
            (mlen.toNat / 128)) ⋆ region (msg + BitVec.ofNat 64 (128 * (mlen.toNat / 128)))
            (mlen.toNat % 128)) ⋆ region kptr 640 ⋆ R) m2 := sep_cast hm2 (by ac_rfl)
        rw [← region_split (by omega), hdiv] at hmg_m
        exact ctStoreBe_call out st (region msg mlen.toNat ⋆ region kptr 640 ⋆ region wk256 256 ⋆
          R) (sep_cast hmg_m (by ac_rfl)) fun m3 hm3 => by
            simpa only [List.append_assoc] using hk m3 (sep_cast hm3 (by ac_rfl))
    cases add128
    · dsimp only [cond]; exact hfin _
    · dsimp only [cond]; t_ct_unfold; exact hfin _
public theorem sha512HashK_ct :
    ∀ xs m tr Q X, sha512HashKCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv sha512HashKFn.body xs m tr Q X := by
  rintro ⟨out, msg, mlen, kptr, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, sha512HashKFn, sha512HashKLeak]; dsimp only [sha512HashKCtSpec] at hpre
  t_ct_unfold; have hule := bv64_ule_maxMsg mlen; dsimp only [CmpOp.evalBits]
  refine ⟨fun hge => by simpa [sha512HashKLeak, hule.1 hge, hge] using hpre, fun hlt => ?_⟩
  have hmok := hule.2 hlt; simp only [hmok, ite_true] at hpre; rcases hpre with ⟨R, hm, hQ⟩
  have hm0 := hm; rw [show hashKWorkBytes = 64 + 256 from rfl, region_split (by decide),
    show BitVec.ofNat 64 64 = (64 : BitVec 64) from rfl] at hm0; rw [hlt]
  refine ctInitIv_call wk (region (wk + 64) 256 ⋆ region out 64 ⋆ region msg mlen.toNat ⋆
      region kptr 640 ⋆ R) (sep_cast hm0 (by ac_rfl)) fun m1 hm1 => by
    t_ct_unfold; refine wpGen_ct_stream_steps false Q X hmok (st := wk) (wk256 := wk + 64)
      (out := out) (msg := msg) (kptr := kptr) (R := R) (sep_cast hm1 (by ac_rfl)) fun m2 hm2 => by
        t_ct_unfold; have hmg : (region out 64 ⋆ region msg mlen.toNat ⋆ region kptr 640 ⋆
          (region wk 64 ⋆ region (wk + 64) 256) ⋆ R) m2 := sep_cast hm2 (by ac_rfl)
        rw [show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← region_split (by decide)] at hmg
        simpa [sha512HashKLeak, hmok, List.append_assoc] using hQ m2 hmg
public theorem sha512Hash_ct :
    ∀ xs m tr Q X, sha512HashCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv sha512HashFn.body xs m tr Q X := by
  rintro ⟨out, msg, mlen, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, sha512HashFn, sha512HashLeak]; dsimp only [sha512HashCtSpec] at hpre
  t_ct_unfold; have hule := bv64_ule_maxMsg mlen; dsimp only [CmpOp.evalBits]
  refine ⟨fun hge => by simpa [sha512HashLeak, hule.1 hge, hge] using hpre, fun hlt => ?_⟩
  have hmok := hule.2 hlt; simp only [hmok, ite_true] at hpre; rcases hpre with ⟨R, hm, hQ⟩
  have hm0 := hm; rw [show hashWorkBytes = 640 + hashKWorkBytes from rfl, region_split (by decide),
    show BitVec.ofNat 64 640 = (640 : BitVec 64) from rfl] at hm0; rw [hlt]
  refine ctInitK_call wk (region (wk + 640) hashKWorkBytes ⋆ region out 64 ⋆
      region msg mlen.toNat ⋆ R) (sep_cast hm0 (by ac_rfl)) fun m1 hm1 => by
    t_ct_unfold
    refine wpGen_ct_call_has (fun r m2 tr2 => r = (1#64, ()) ∧ (region out 64 ⋆
        region msg mlen.toNat ⋆ region wk 640 ⋆ region (wk + 640) hashKWorkBytes ⋆ R) m2 ∧
        tr2 = tr ++ sha512HashLeak out msg mlen wk) ?_ ?_
    · simp only [sha512CtEnv, sha512HashKCtSpec, ctSpecCond, vals, Arg.val, hmok, ite_true]
      exact ⟨R, sep_cast hm1 (by ac_rfl), fun m2 hm2 => ⟨trivial, hm2, by simp [sha512HashLeak,
        hmok, List.append_assoc]⟩⟩
    · rintro _ m2 tr2 ⟨rfl, hm2, rfl⟩; t_ct_unfold
      have hmg : (region out 64 ⋆ region msg mlen.toNat ⋆ (region wk 640 ⋆ region (wk +
        BitVec.ofNat 64 640) hashKWorkBytes) ⋆ R) m2 := sep_cast hm2 (by ac_rfl)
      rw [← region_split (by decide)] at hmg; exact hQ m2 hmg
private theorem hmacSha512_ct_xor_iv_comp (wk pad : BitVec 64)
    {R0 : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) [i64]} {m : Mem 64} {tr0 : LeakTrace}
    (Q : PostG LeakTrace [i64]) (X : XPostG LeakTrace) (hm : (region wk 640 ⋆
      region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆ R0) m)
    (hk : ∀ m', (region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
        region (wk + 960) 128 ⋆ R0) m' → wpGen ObsSem.ct sha512CtEnv Q X k m'
        (tr0 ++ forLeak 16 (fun i => [.load i64 ((wk + 960) + BitVec.ofNat 64 (8 * i)),
          .store i64 ((wk + 832) + BitVec.ofNat 64 (8 * i))]) ++ [.call "sha512_init_iv"] ++
          sha512InitIvLeak (wk + 640) ++ [.call "sha512_compress_w"] ++
          sha512CompressWLeak (wk + 640) (wk + 832) wk (wk + 704))) :
    wpGen ObsSem.ct sha512CtEnv Q X (xorPadBlockK (wk + 832) (wk + 960) pad
        (.call "sha512_init_iv" (as := [i64]) (bs := []) (.var (wk + 640), ()) fun _ =>
         .call "sha512_compress_w" (as := [i64, i64, i64, i64]) (bs := [])
           (.var (wk + 640), .var (wk + 832), .var wk, .var (wk + 704), ()) fun _ => k))
      m tr0 := by
  have h704 : region (wk + 704) 256 = region (wk + 704) 128 ⋆ region (wk + 832) 128 := by
    rw [show (256 : Nat) = 128 + 128 from rfl, region_split (by decide),
      show (wk + 704) + BitVec.ofNat 64 128 = wk + 832 by rw [BitVec.add_assoc]; rfl]
  rw [h704] at hm; obtain ⟨Rxor, hRxor⟩ : ∃ Rxor, Rxor = region wk 640 ⋆ region (wk + 640) 64 ⋆
    region (wk + 704) 128 ⋆ R0 := ⟨_, rfl⟩
  refine wpGen_ct_xorPadBlock (wk + 832) (wk + 960) pad (R := Rxor)
    (by rw [hRxor]; exact sep_cast hm (by ac_rfl)) fun m1 hm1 => ?_
  rw [hRxor] at hm1
  refine ctInitIv_call (wk + 640) (region wk 640 ⋆ region (wk + 704) 128 ⋆
      region (wk + 832) 128 ⋆ region (wk + 960) 128 ⋆ R0) (sep_cast hm1 (by ac_rfl))
    fun m2 hm2 => ctCompressW_call (wk + 640) (wk + 832) wk (wk + 704) (region (wk + 960) 128 ⋆
      R0) (sep_cast hm2 (by ac_rfl)) fun m3 hm3 => by
    have hm3' : (region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
        region (wk + 960) 128 ⋆ R0) m3 := by rw [h704]; exact sep_cast hm3 (by ac_rfl)
    simpa only [List.append_assoc] using hk m3 hm3'
private theorem sep_hmac_m11_perm {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ (E ⋆ (F ⋆ G))) m) : ((F ⋆ A) ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ G)) m := by
  have h1 : (((A ⋆ B ⋆ C) ⋆ D) ⋆ (E ⋆ F ⋆ G)) m := by simpa only [sep_assoc] using h
  have h2 : ((A ⋆ (B ⋆ C ⋆ D)) ⋆ (F ⋆ (E ⋆ G))) m := by
    rw [show E ⋆ F ⋆ G = F ⋆ (E ⋆ G) by ac_rfl] at h1; simpa only [sep_assoc] using h1
  simpa only [sep_assoc] using (sep_cast h2 (by ac_rfl) : ((F ⋆ A) ⋆ ((B ⋆ C ⋆ D) ⋆ (E ⋆ G))) m)
private theorem sep_hmac_m12_perm {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : ((F ⋆ A) ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ G)) m) : ((C ⋆ A ⋆ D ⋆ E ⋆ B) ⋆ (F ⋆ G)) m := by
  have h1 : ((F ⋆ A) ⋆ ((B ⋆ C ⋆ D) ⋆ (E ⋆ G))) m := by simpa only [sep_assoc] using h
  have h2 : ((A ⋆ (B ⋆ C ⋆ D) ⋆ E) ⋆ (F ⋆ G)) m := sep_cast h1 (by ac_rfl)
  rw [show A ⋆ (B ⋆ C ⋆ D) ⋆ E = C ⋆ A ⋆ D ⋆ E ⋆ B by ac_rfl] at h2; exact h2
private theorem ctFin64_call {st msg kptr wk : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) [i64]} {m : Mem 64} {tr : LeakTrace} (Q : PostG LeakTrace [i64])
    (X : XPostG LeakTrace) (hm : (region st 64 ⋆ region msg 64 ⋆ region kptr 640 ⋆
      region wk 256 ⋆ R) m) (hk : ∀ m', (region st 64 ⋆ region msg 64 ⋆ region kptr 640 ⋆
        region wk 256 ⋆ R) m' → wpGen ObsSem.ct sha512CtEnv Q X k m'
        (tr ++ [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak st msg 64 kptr wk)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
      "sha512_finalize_tail" (.var st, .var msg, .imm 64, .imm 192, .var kptr, .var wk, ())
      fun _ => k) m tr := by
  refine wpGen_ct_call_has (fun _ m1 tr1 => (region st 64 ⋆ region msg 64 ⋆ region kptr 640 ⋆
      region wk 256 ⋆ R) m1 ∧ tr1 = (tr ++ [.call "sha512_finalize_tail"]) ++
      sha512FinalizeTailLeak st msg 64 kptr wk) ?_ ?_
  · simp only [sha512CtEnv, sha512FinalizeTailCtSpec, vals, Arg.val]
    exact ⟨64, R, by decide, by decide, by decide, hm, fun _ hm1 => ⟨hm1, trivial⟩⟩
  · rintro ⟨⟩ m1 tr1 ⟨hm1, rfl⟩; simpa only [List.append_assoc] using hk m1 hm1
private theorem hmacSha512_ct_after_key {out key klen msg mlen wk : BitVec 64}
    {R : Mem 64 → Prop} {m3 : Mem 64} {tr trA : LeakTrace} (Q : PostG LeakTrace [i64])
    (X : XPostG LeakTrace) (hkok : klen.toNat < maxMsgBytes) (hmok : mlen.toNat < maxMsgBytes)
    (hQ : ∀ m', (region out 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
        region wk hmacWorkBytes ⋆ R) m' →
      Q (1#64, ()) m' (tr ++ hmacSha512Leak out key klen msg mlen wk))
    (htrA : trA = tr ++ [.branch false, .branch false, .call "sha512_init_k"] ++
      sha512InitKLeak wk ++ forLeak 16 (fun i => [.store i64 ((wk + 960) + BitVec.ofNat 64
        (8 * i))]) ++ (if 128 < klen.toNat then [.branch true, .call "sha512_hash_k"] ++
          sha512HashKLeak (wk + 960) key klen wk (wk + 640) else [.branch false] ++ forLeak
          klen.toNat fun i => [.load i8 (key + BitVec.ofNat 64 i), .store i8 ((wk + 960) +
          BitVec.ofNat 64 i)])) (hm3 : (region wk 640 ⋆ region (wk + 640) 64 ⋆
      region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆ region (wk + 1088) 64 ⋆
      region out 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆ R) m3) :
    wpGen ObsSem.ct sha512CtEnv Q X (xorPadBlockK (wk + 832) (wk + 960) ipadWord64
        (.call "sha512_init_iv" (as := [i64]) (bs := []) (.var (wk + 640), ()) fun _ =>
         .call "sha512_compress_w" (as := [i64, i64, i64, i64]) (bs := [])
           (.var (wk + 640), .var (wk + 832), .var wk, .var (wk + 704), ()) fun _ =>
         .let_ (op2 (.lshr i64) (.var mlen) (.imm 7)) fun (nb, _) =>
         .let_ (op2 (.and i64) (.var mlen) (.imm 127)) fun (rem, _) =>
         .let_ (op1 (.not i64) (.imm 127)) fun (mask, _) =>
         .let_ (op2 (.and i64) (.var mlen) (.var mask)) fun (al, _) =>
         .call "sha512_compress_blocks" (as := [i64, i64, i64, i64, i64]) (bs := [])
           (.var (wk + 640), .var msg, .var nb, .var wk, .var (wk + 704), ()) fun _ =>
         .let_ (op2 (.add i64) (.var msg) (.var al)) fun (tailp, _) =>
         .let_ (op2 (.add i64) (.var mlen) (.imm 128)) fun (tot, _) =>
         .call "sha512_finalize_tail" (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
           (.var (wk + 640), .var tailp, .var rem, .var tot, .var wk, .var (wk + 704), ()) fun _ =>
         .call "sha512_store_be" (as := [i64, i64]) (bs := [])
           (.var (wk + 1088), .var (wk + 640), ()) fun _ =>
         xorPadBlockK (wk + 832) (wk + 960) opadWord64
           (.call "sha512_init_iv" (as := [i64]) (bs := []) (.var (wk + 640), ()) fun _ =>
            .call "sha512_compress_w" (as := [i64, i64, i64, i64]) (bs := [])
              (.var (wk + 640), .var (wk + 832), .var wk, .var (wk + 704), ()) fun _ =>
            .call "sha512_finalize_tail" (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
              (.var (wk + 640), .var (wk + 1088), .imm 64, .imm 192, .var wk, .var (wk + 704), ())
              fun _ => .call "sha512_store_be" (as := [i64, i64]) (bs := [])
              (.var out, .var (wk + 640), ()) fun _ => .ret (.imm 1, ())))) m3 trA := by
  obtain ⟨Rrest, hRrest⟩ : ∃ Rrest, Rrest = region key klen.toNat ⋆ region msg mlen.toNat :=
    ⟨_, rfl⟩
  obtain ⟨Rrr, hRrr⟩ : ∃ Rrr, Rrr = Rrest ⋆ R := ⟨_, rfl⟩
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = region (wk + 1088) 64 ⋆ region out 64 ⋆ Rrr := ⟨_, rfl⟩
  have hm3' : (region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
      region (wk + 960) 128 ⋆ R0) m3 := by rw [hR0, hRrr, hRrest]; exact sep_cast hm3 (by ac_rfl)
  refine hmacSha512_ct_xor_iv_comp wk ipadWord64 Q X (R0 := R0) hm3' fun m6 hm6 => by
    t_ct_unfold; obtain ⟨R1, hR1⟩ : ∃ R1, R1 = region (wk + 960) 128 ⋆ region out 64 ⋆
      region key klen.toNat ⋆ R := ⟨_, rfl⟩
    refine wpGen_ct_stream_steps true Q X hmok (st := wk + 640) (wk256 := wk + 704)
      (out := wk + 1088) (msg := msg) (kptr := wk) (R := R1)
      (by rw [hR0, hRrr, hRrest] at hm6; rw [hR1]; exact sep_cast hm6 (by ac_rfl))
      fun m7 hm7 => ?_
    refine hmacSha512_ct_xor_iv_comp wk opadWord64 Q X (R0 := R0)
      (by rw [hR1] at hm7; rw [hR0, hRrr, hRrest]; exact sep_cast hm7 (by ac_rfl))
      fun m10 hm10 => ?_
    obtain ⟨Rext, hRext⟩ : ∃ Rext, Rext = region out 64 ⋆ Rrr := ⟨_, rfl⟩
    obtain ⟨Rfin, hRfin⟩ : ∃ Rfin, Rfin = region (wk + 960) 128 ⋆ Rext := ⟨_, rfl⟩
    have hmg2 : (region (wk + 640) 64 ⋆ region (wk + 1088) 64 ⋆ region wk 640 ⋆
        region (wk + 704) finalizeWorkBytes ⋆ Rfin) m10 := by
      rw [hR0] at hm10; rw [show finalizeWorkBytes = 256 from rfl, hRfin, hRext]
      exact sep_cast hm10 (by ac_rfl)
    refine ctFin64_call (R := Rfin) Q X (by simpa [finalizeWorkBytes] using hmg2) fun m11 hm11 => by
      rw [hRfin, hRext] at hm11; refine ctStoreBe_call out (wk + 640) (region (wk + 1088) 64 ⋆
          region wk 640 ⋆ region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆ Rrr)
          (sep_hmac_m11_perm hm11) fun m12 hm12 => by
        t_ct_unfold; have hm12_wk : (region wk hmacWorkBytes ⋆ (region out 64 ⋆ Rrr)) m12 := by
          rw [region_hmacWorkBytes wk]; exact sep_hmac_m12_perm hm12
        rw [hRrr, hRrest] at hm12_wk
        have hfin := hQ m12 (sep_cast hm12_wk (by ac_rfl)); rw [htrA]
        simp only [hmacSha512Leak, hkok, hmok, ite_true, List.append_assoc] at hfin ⊢; exact hfin
public theorem hmacSha512_ct :
    ∀ xs m tr Q X, hmacSha512CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv hmacSha512Fn.body xs m tr Q X := by
  rintro ⟨out, key, klen, msg, mlen, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hmacSha512Fn, hmacSha512Leak]; dsimp only [hmacSha512CtSpec] at hpre
  t_ct_unfold; have huk := bv64_ule_maxMsg klen; have hum := bv64_ule_maxMsg mlen
  dsimp only [CmpOp.evalBits]; refine ⟨fun hge_k => ?_, fun hlt_k => ?_⟩
  · simpa [hmacSha512Leak, huk.1 hge_k, hge_k] using hpre
  · have hkok := huk.2 hlt_k; refine ⟨fun hge_m => ?_, fun hlt_m => ?_⟩
    · simpa [hmacSha512Leak, hkok, hum.1 hge_m, hlt_k, hge_m] using hpre
    · have hmok := hum.2 hlt_m; simp only [hkok, hmok, and_true, ite_true] at hpre
      rcases hpre with ⟨R, hm, hQ⟩
      have hwk_al : (region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ region (wk +
          960) 128 ⋆ region (wk + 1088) 64 ⋆ region out 64 ⋆ region key klen.toNat ⋆ region msg
          mlen.toNat ⋆ R) m := by rw [region_hmacWorkBytes wk] at hm; exact sep_cast hm (by ac_rfl)
      obtain ⟨Rk, hRk⟩ : ∃ Rk, Rk = region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ region (wk +
        960) 128 ⋆ region (wk + 1088) 64 ⋆ region out 64 ⋆ region key klen.toNat ⋆ region msg
        mlen.toNat ⋆ R := ⟨_, rfl⟩
      rw [hlt_k, hlt_m]
      refine ctInitK_call wk Rk (by rw [hRk]; exact sep_cast hwk_al (by ac_rfl)) fun m1 hm1 => by
        t_ct_unfold; rw [hRk] at hm1
        obtain ⟨Rz, hRz⟩ : ∃ Rz, Rz = region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704)
          256 ⋆ region key klen.toNat ⋆ region (wk + 1088) 64 ⋆ region out 64 ⋆ region msg
          mlen.toNat ⋆ R := ⟨_, rfl⟩
        refine wpGen_ct_zeroU64 (wk + 960) 16#64 (len := 128) (R := Rz) (by decide) (by decide)
          (by rw [hRz]; exact sep_cast hm1 (by ac_rfl)) fun m2 hm2 => ?_
        t_ct_unfold; rw [hRz] at hm2
        let trA := tr ++ [.branch false, .branch false, .call "sha512_init_k"] ++
          sha512InitKLeak wk ++ forLeak 16 (fun i => [.store i64 ((wk + 960) + BitVec.ofNat 64
            (8 * i))]) ++ (if 128 < klen.toNat then [.branch true, .call "sha512_hash_k"] ++
              sha512HashKLeak (wk + 960) key klen wk (wk + 640) else [.branch false] ++ forLeak
              klen.toNat fun i => [.load i8 (key + BitVec.ofNat 64 i), .store i8 ((wk + 960) +
              BitVec.ofNat 64 i)])
        let Inv0 : Mem 64 → Prop := region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
          region (wk + 960) 128 ⋆ region (wk + 1088) 64 ⋆ region out 64 ⋆ region key klen.toNat ⋆
          region msg mlen.toNat ⋆ R
        refine wpGen_ct_join_group (ts := []) (fun _ m' tr' => Inv0 m' ∧ tr' = trA) ?_ ?_
        · exact fun _ _ m3 tr3 ⟨hm3, htr3⟩ => by
            t_ct_unfold; subst htr3; exact hmacSha512_ct_after_key Q X hkok hmok hQ rfl hm3
        · intro J hJ
          have hugt := bv64_ugt_const klen (c := 128) (by decide)
          have h960 : region (wk + 960) 128 = region (wk + 960) 64 ⋆ region (wk + 1024) 64 := by
            rw [show (128 : Nat) = 64 + 64 from rfl, region_split (by decide),
              show (wk + 960) + BitVec.ofNat 64 64 = wk + 1024 by rw [BitVec.add_assoc]; rfl]
          have hk320 : region (wk + 640) hashKWorkBytes = region (wk + 640) 64 ⋆
              region (wk + 704) 256 := by
            rw [show hashKWorkBytes = 64 + 256 from rfl, region_split (by decide),
              show (wk + 640) + BitVec.ofNat 64 64 = wk + 704 by rw [BitVec.add_assoc]; rfl]
          t_ct_unfold; dsimp only [CmpOp.evalBits]; refine ⟨fun hgt => ?_, fun hle => ?_⟩
          · have hkgt := hugt.1 hgt
            obtain ⟨Rtail, hRtail⟩ : ∃ Rtail, Rtail = region (wk + 1088) 64 ⋆ region out 64 ⋆
              region msg mlen.toNat ⋆ R := ⟨_, rfl⟩
            have hm2_960 := hm2; rw [h960] at hm2_960
            have hm2_sp : (region (wk + 960) 64 ⋆ region key klen.toNat ⋆ region wk 640 ⋆
                region (wk + 640) hashKWorkBytes ⋆ (region (wk + 1024) 64 ⋆ Rtail)) m2 := by
              rw [hk320, hRtail]; exact sep_cast hm2_960 (by ac_rfl)
            refine wpGen_ct_call_has (fun _ m3 tr3 => (region (wk + 960) 64 ⋆ region key
                klen.toNat ⋆ region wk 640 ⋆ region (wk + 640) hashKWorkBytes ⋆
                (region (wk + 1024) 64 ⋆ Rtail)) m3 ∧ tr3 = trA) ?_ ?_
            · simp only [sha512CtEnv, sha512HashKCtSpec, ctSpecCond, vals, Arg.val, hkok, ite_true]
              have h16 : (16#64 : BitVec 64).toNat = 16 := by decide
              exact ⟨region (wk + 1024) 64 ⋆ Rtail, hm2_sp, fun m3 hm3 => ⟨hm3, by
                rw [hgt]; dsimp only [trA]; simp [hkgt, h16, List.append_assoc]⟩⟩
            · rintro _ m3 tr3 ⟨hm3, rfl⟩; t_ct_unfold
              have hm3' : (region wk 640 ⋆ region (wk + 640) hashKWorkBytes ⋆
                  (region (wk + 960) 64 ⋆ region (wk + 1024) 64) ⋆ Rtail ⋆
                  region key klen.toNat) m3 := sep_cast hm3 (by ac_rfl)
              rw [hk320, ← h960, hRtail] at hm3'
              exact hJ () m3 _ ⟨by dsimp only [Inv0]; exact sep_cast hm3' (by ac_rfl), rfl⟩
          · have hkle := hugt.2 hle; have hle' : (128#64).ult klen = false := hle
            obtain ⟨Rcpy, hRcpy⟩ : ∃ Rcpy, Rcpy = region wk 640 ⋆ region (wk + 640) 64 ⋆
              region (wk + 704) 256 ⋆ region (wk + 1088) 64 ⋆ region out 64 ⋆ region msg
              mlen.toNat ⋆ R := ⟨_, rfl⟩
            refine wpGen_ct_copyBytes (wk + 960) key klen (dlen := 128) (slen := klen.toNat) (R :=
              Rcpy) (Nat.le_of_not_lt hkle) (Nat.le_refl _) (by decide) (Nat.le_of_lt klen.isLt)
              (by rw [hRcpy]; exact sep_cast hm2 (by ac_rfl)) fun m3 hm3 => by
                t_ct_unfold; rw [hRcpy] at hm3
                exact hJ () m3 _ ⟨by dsimp only [Inv0]; exact sep_cast hm3 (by ac_rfl),
                  by simp [trA, hkle, hle', List.append_assoc]⟩
public theorem hkdfExtractSha512_ct : ∀ xs m tr Q X, hkdfExtractSha512CtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha512CtEnv hkdfExtractSha512Fn.body xs m tr Q X := by
  rintro ⟨prk, salt, slen, ikm, ilen, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hkdfExtractSha512Fn, hkdfExtractSha512Leak]
  dsimp only [hkdfExtractSha512CtSpec] at hpre
  by_cases hok : slen.toNat < maxMsgBytes ∧ ilen.toNat < maxMsgBytes
  · simp only [hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (1#64, ()) ∧ Q (1#64, ()) m1 tr1 ∧
        tr1 = tr ++ hkdfExtractSha512Leak prk salt slen ikm ilen wk) ?_ ?_
    · simp only [sha512CtEnv, hmacSha512CtSpec, vals, Arg.val, hok]; exact ⟨R, hm, fun m1 hm1 =>
        ⟨rfl, List.append_assoc _ _ _ ▸ hQ m1 hm1, by simp [hkdfExtractSha512Leak,
        List.append_assoc]⟩⟩
    · rintro _ m1 tr1 ⟨rfl, hQ, rfl⟩; t_ct_unfold; exact hQ
  · simp only [hok, ite_false] at hpre
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (0#64, ()) ∧ Q (0#64, ()) m1 tr1 ∧
        tr1 = tr ++ hkdfExtractSha512Leak prk salt slen ikm ilen wk) ?_ ?_
    · simp only [sha512CtEnv, hmacSha512CtSpec, vals, Arg.val, hok, ite_false]; exact ⟨trivial,
        List.append_assoc _ _ _ ▸ hpre, by simp [hkdfExtractSha512Leak, List.append_assoc]⟩
    · rintro _ m1 tr1 ⟨rfl, hQ, rfl⟩; t_ct_unfold; exact hQ
public abbrev hmacCtPre (out key klen msg mlen wk : BitVec 64) (m : Mem 64) : Prop :=
  if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then ∃ R, (region out 64 ⋆
    region key klen.toNat ⋆ region msg mlen.toNat ⋆ region wk hmacWorkBytes ⋆ R) m else True
public theorem sha512CompressW_isCT : Func.IsCT sha512CtEnv sha512CompressWFn.body (fun (p :
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1, p.2.2.1, p.2.2.2, ()))
    (fun _ m => m) (fun p m => ∃ R, (region p.1 64 ⋆ region p.2.1 128 ⋆ region p.2.2.1 640 ⋆
      region p.2.2.2 128 ⋆ R) m) (fun p => sha512CompressWLeak p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  fun _ _ _ ⟨_, hm⟩ => sha512CompressW_ct sha512CtEnv hm fun _ _ => rfl
private theorem isCT_of_cond_ct {as : List Ty} {body : Func as [i64]} {P : Type}
    {arg : P → Mem 64 → Tup Val as} {cond : P → Prop} [∀ p, Decidable (cond p)]
    {reg : P → Mem 64 → Prop} {leak : P → LeakTrace} (hct : ∀ p m tr₀ Q, ctSpecCond (cond p)
      (reg p) (leak p) Q m tr₀ → Func.wpGen ObsSem.ct sha512CtEnv body (arg p m) m tr₀ Q
      (fun _ _ _ _ _ => False)) : Func.IsCT sha512CtEnv body arg (fun _ m => m) (fun p m => if
      cond p then ∃ R, (reg p ⋆ R) m else True) leak := by
  intro p m tr₀ hval; apply hct p m tr₀; dsimp only [ctSpecCond]
  split
  · next hok => simp only [hok] at hval; rcases hval with ⟨R, hm⟩; exact ⟨R, hm, fun _ _ => rfl⟩
  · exact rfl
public theorem sha512Hash_isCT : Func.IsCT sha512CtEnv sha512HashFn.body (fun (p :
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1, p.2.2.1, p.2.2.2, ()))
    (fun _ m => m) (fun p m => if p.2.2.1.toNat < maxMsgBytes then ∃ R, (region p.1 64 ⋆
      region p.2.1 p.2.2.1.toNat ⋆ region p.2.2.2 hashWorkBytes ⋆ R) m else True)
    (fun p => sha512HashLeak p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  isCT_of_cond_ct fun _ m tr₀ Q h => sha512Hash_ct _ m tr₀ Q _ h
public theorem hmacSha512_isCT : Func.IsCT sha512CtEnv hmacSha512Fn.body (fun (p : BitVec 64 ×
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1, p.2.2.1,
      p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ())) (fun _ m => m) (fun p m => hmacCtPre p.1 p.2.1
      p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m)
    (fun p => hmacSha512Leak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
  isCT_of_cond_ct fun _ m tr₀ Q h => hmacSha512_ct _ m tr₀ Q _ h
public theorem hkdfExtractSha512_isCT : Func.IsCT sha512CtEnv hkdfExtractSha512Fn.body (fun (p :
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1,
      p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ())) (fun _ m => m) (fun p m => hmacCtPre p.1
      p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m)
    (fun p => hkdfExtractSha512Leak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
  isCT_of_cond_ct fun _ m tr₀ Q h => hkdfExtractSha512_ct _ m tr₀ Q _ h
public theorem hmacSha512_noninterference {out key klen msg mlen wk : BitVec 64} {m₁ m₂ : Mem 64}
    (h1 : hmacCtPre out key klen msg mlen wk m₁) (h2 : hmacCtPre out key klen msg mlen wk m₂) :
    ∃ L, Func.wpGen ObsSem.ct sha512CtEnv hmacSha512Fn.body (out, key, klen, msg, mlen, wk, ()) m₁
        [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      Func.wpGen ObsSem.ct sha512CtEnv hmacSha512Fn.body (out, key, klen, msg, mlen, wk, ()) m₂
        [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference hmacSha512_isCT (pub := (out, key, klen, msg, mlen, wk)) h1 h2
end ConstantTime

end LeanQbe.T.Examples.Crypto.Sha512
