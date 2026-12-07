module

public import LeanQbe.T.ZeroPeelAffine
public import LeanQbe.T.ZeroPeel
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.GroupLfpLemmas
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.PassFlatKit
public import LeanQbe.T.ZeroPeelAffineLemmas1
public import LeanQbe.T.ZeroPeelAffineLemmas2
public import LeanQbe.T.ZeroPeelLemmas1
public import LeanQbe.T.ZeroPeelLemmas2
public import LeanQbe.T.ZeroPeelLemmas3
public import Kraken.Mem
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas

/-!
# Soundness Helpers for `LeanQbe.T.ZeroPeelAffine` (Part 3: Wide Body & Alias Guard WP)
-/

set_option autoImplicit false

namespace LeanQbe.T
open Std Std.ExtHashMap
namespace ZeroPeelAffine
open PassFlatKit (pushTup_singleton)

/-! ## Section 4: `mkAffStoreChain_wp`, `emitAffineStreams_wp`, & `mkAffineWideWrapper_wp` -/

private theorem liftOp_add_wp {w : Nat} (hw : w = 32 ∨ w = 64) {x y : BitVec w}
    {K : Tup Val [.bits w] → Prop} (hK : K (x + y, ())) :
    OpCode.wp (OpCode.add (.bits w))
      (vals ((.var x : Arg Val (.bits w)), (.imm y : Arg Val (.bits w)), ())) K := by
  rcases hw with rfl | rfl <;>
    (rw [OpCode.wp_add]; dsimp only [lift2, vals, Arg.val, Ty.hasFloat]; exact hK)

public theorem liftOp_add_args_wp {w : Nat} (hw : w = 32 ∨ w = 64)
    {a b : Arg Val (.bits w)} {K : Tup Val [.bits w] → Prop} (hK : K (a.val + b.val, ())) :
    OpCode.wp (OpCode.add (.bits w)) (vals (a, b, ())) K := by
  rcases hw with rfl | rfl <;>
    (rw [OpCode.wp_add]; dsimp only [lift2, vals, Arg.val, Ty.hasFloat];
     cases a <;> cases b <;> exact hK)

private theorem liftOp_sub_args_wp {w : Nat} (hw : w = 32 ∨ w = 64)
    {a b : Arg Val (.bits w)} {K : Tup Val [.bits w] → Prop} (hK : K (a.val - b.val, ())) :
    OpCode.wp (OpCode.sub (.bits w)) (vals (a, b, ())) K := by
  rcases hw with rfl | rfl <;>
    (rw [OpCode.wp_sub]; dsimp only [lift2, vals, Arg.val, Ty.hasFloat];
     cases a <;> cases b <;> exact hK)

public theorem liftOp_mul_args_wp {w : Nat} (hw : w = 32 ∨ w = 64)
    {a b : Arg Val (.bits w)} {K : Tup Val [.bits w] → Prop} (hK : K (a.val * b.val, ())) :
    OpCode.wp (OpCode.mul (.bits w)) (vals (a, b, ())) K := by
  rcases hw with rfl | rfl <;>
    (rw [OpCode.wp_mul]; dsimp only [lift2, vals, Arg.val, Ty.hasFloat];
     cases a <;> cases b <;> exact hK)

public theorem liftOp_cmp_args_wp {w : Nat} (hw : w = 32 ∨ w = 64) {o : CmpOp}
    {a b : Arg Val (.bits w)} {K : Tup Val [.bool] → Prop} (hK : K (o.evalBits a.val b.val, ())) :
    OpCode.wp (OpCode.cmp o (.bits w) .bool rfl) (vals (a, b, ())) K := by
  rcases hw with rfl | rfl <;>
    (rw [OpCode.wp_cmp _ _ rfl]; dsimp only [liftCmp, vals, Arg.val, Ty.hasFloat];
     cases a <;> cases b <;> exact hK)

private theorem liftOp_or_wp {a b : Arg Val .bool} {K : Tup Val [.bool] → Prop}
    (hK : K ((a.val || b.val), ())) : OpCode.wp (OpCode.or .bool) (vals (a, b, ())) K := by
  rw [OpCode.wp_or]; dsimp only [lift2, vals, Arg.val, Ty.hasFloat]
  cases a <;> cases b <;> exact hK

public theorem liftOp_or64_args_wp {a b : Arg Val i64} {K : Tup Val [i64] → Prop}
    (hK : K ((a.val ||| b.val), ())) : OpCode.wp (OpCode.or i64) (vals (a, b, ())) K := by
  rw [OpCode.wp_or]; dsimp only [lift2, vals, Arg.val, i64, Ty.hasFloat]
  cases a <;> cases b <;> exact hK

public theorem liftOp_shl64_args_wp {a : Arg Val i64} {s : BitVec 64} {K : Tup Val [i64] → Prop}
    (hK : K (a.val <<< (s.toNat % 64), ())) :
    OpCode.wp (OpCode.shl i64) (vals (a, (.imm s : Arg Val i64), ())) K := by
  rw [OpCode.wp_shl]; dsimp only [lift2, vals, Arg.val, i64, Ty.hasFloat]; cases a <;> exact hK

public theorem liftOp_zext32_wp {a : Arg Val i32} {K : Tup Val [i64] → Prop}
    (hK : K (a.val.setWidth 64, ())) : OpCode.wp (OpCode.zext 32 64) (vals (a, ())) K := by
  rw [OpCode.wp_zext]; dsimp only [vals, Arg.val]; exact ⟨by decide, hK⟩

public theorem liftOp_trunc64_32_wp {a : Arg Val i64} {K : Tup Val [i32] → Prop}
    (hK : K (a.val.setWidth 32, ())) : OpCode.wp (OpCode.trunc 64 32) (vals (a, ())) K := by
  rw [OpCode.wp_trunc]; dsimp only [vals, Arg.val]; exact ⟨by decide, hK⟩

public theorem liftOp_copy_wp {w : Nat} (hw : w = 32 ∨ w = 64) {a : Arg Val (.bits w)}
    {K : Tup Val [.bits w] → Prop} (hK : K (a.val, ())) :
    OpCode.wp (OpCode.copy (.bits w)) (vals (a, ())) K := by
  rcases hw with rfl | rfl <;> (rw [OpCode.wp_copy]; dsimp only [vals, Arg.val]; exact hK)

public theorem denoteArg_var0 {V : Ty → Type} {t : Ty} (v : V t)
    (vs : List ((t' : Ty) × V t')) :
    denoteArg (⟨t, v⟩ :: vs) (.var 0 : Arg K t) = some (.var v) := by
  dsimp only [denoteArg, lookupV]; rw [ZeroPeel.listGet?_cons_zero_eq]; dsimp only
  rw [PassFlatKit.castTy_self]

private theorem denoteArg_var1 {V : Ty → Type} {t0 t1 : Ty} (v0 : V t0) (v1 : V t1)
    (vs : List ((t' : Ty) × V t')) :
    denoteArg (⟨t0, v0⟩ :: ⟨t1, v1⟩ :: vs) (.var 1 : Arg K t1) = some (.var v1) := by
  dsimp only [denoteArg, lookupV, listGet?]; rw [PassFlatKit.castTy_self]

private theorem lookupV_cons_succ {V : Ty → Type} (vs : List ((t' : Ty) × V t'))
    {t t0 : Ty} (v0 : V t0) (idx : Nat) :
    lookupV (⟨t0, v0⟩ :: vs) t (idx + 1) = lookupV vs t idx := rfl

public theorem lookupV_lvl_push {V : Ty → Type} {vs vsOuter : List ((t : Ty) × V t)}
    {t u : Ty} {x : V t} {y : V u} {lvl : Nat} (hlt : lvl < vs.length)
    (h : lookupV (vs ++ vsOuter) t (vs.length - 1 - lvl) = some x) :
    lookupV ((⟨u, y⟩ :: vs) ++ vsOuter) t ((⟨u, y⟩ :: vs).length - 1 - lvl) = some x := by
  rw [List.length_cons, List.cons_append,
    show vs.length + 1 - 1 - lvl = (vs.length - 1 - lvl) + 1 by omega]
  exact h

public theorem lookupV_lvl_push2 {V : Ty → Type} {vs vsOuter : List ((t : Ty) × V t)}
    {t u1 u2 : Ty} {x : V t} {y1 : V u1} {y2 : V u2} {lvl : Nat} (hlt : lvl < vs.length)
    (h : lookupV (vs ++ vsOuter) t (vs.length - 1 - lvl) = some x) :
    lookupV ((⟨u1, y1⟩ :: ⟨u2, y2⟩ :: vs) ++ vsOuter) t
      ((⟨u1, y1⟩ :: ⟨u2, y2⟩ :: vs).length - 1 - lvl) = some x :=
  lookupV_lvl_push (by rw [List.length_cons]; omega) (lookupV_lvl_push hlt h)

public theorem lookupV_lvl_append {V : Ty → Type} :
    (extra : List ((t' : Ty) × V t')) → {vs vsOuter : List ((t : Ty) × V t)} →
    {t : Ty} → {x : V t} → {lvl : Nat} → lvl < vs.length →
    lookupV (vs ++ vsOuter) t (vs.length - 1 - lvl) = some x →
    lookupV ((extra ++ vs) ++ vsOuter) t ((extra ++ vs).length - 1 - lvl) = some x
  | [], _, _, _, _, _, _, h => h
  | ⟨u, y⟩ :: rest, vs, vsOuter, t, x, lvl, hlt, h => by
    have hRec := lookupV_lvl_append rest hlt h
    rw [List.cons_append]
    exact lookupV_lvl_push (by rw [List.length_append]; omega) hRec

public theorem lookupL_0 {L : List Ty → Type} {ts : List Ty} (l : L ts)
    (ls : List ((ts' : List Ty) × L ts')) : lookupL (⟨ts, l⟩ :: ls) ts 0 = some l := by
  dsimp only [lookupL]; rw [ZeroPeel.listGet?_cons_zero_eq]; dsimp only
  exact ZeroPeel.castListTy_self ts l

public theorem lookupL_1 {L : List Ty → Type} {ts ts0 : List Ty} (l0 : L ts0) (l : L ts)
    (ls : List ((ts' : List Ty) × L ts')) :
    lookupL (⟨ts0, l0⟩ :: ⟨ts, l⟩ :: ls) ts 1 = some l := by
  dsimp only [lookupL, listGet?]; exact ZeroPeel.castListTy_self ts l

private theorem storeMem_i64_prepend_bytes (mem : Mem 64) (a : BitVec 64) (x : BitVec 64)
    (rest : List UInt8) (hLen : 8 + rest.length ≤ 2 ^ 64) :
    (storeMem mem i64 a x).storeBytes (a + BitVec.ofNat 64 8) rest =
      mem.storeBytes a (Int.toBytes 8 x.toInt ++ rest) := by
  rw [ZeroPeel.storeMem_eq_storeBytes]
  have h8 : (Int.toBytes (i64 : Ty).bytes
      ((toBits i64 x).setWidth (8 * (i64 : Ty).bytes)).toInt).length = 8 := by
    rw [Int.toBytes_length]; rfl
  have hApp := ZeroPeel.storeBytes_append mem a
    (Int.toBytes (i64 : Ty).bytes ((toBits i64 x).setWidth (8 * (i64 : Ty).bytes)).toInt)
    rest (by rw [h8]; exact hLen)
  rw [h8] at hApp
  rw [show (i64 : Ty).bytes = 8 from rfl] at hApp
  have hSW : ((toBits i64 x).setWidth (8 * 8)) = x := by
    apply BitVec.eq_of_toNat_eq
    simp [toBits]
  rw [hSW] at hApp
  exact hApp

@[expose] public def mkAffCursVal :
    (stores : List AffStoreSpec) → (ss : List AffStream) → ss.length = stores.length →
    (AffStream → BitVec 64) → Tup Val (stores.map fun _ => i64)
  | [], [], _, _ => ()
  | _ :: rest, s :: restSs, hLen, f =>
    (f s, mkAffCursVal rest restSs (Nat.succ.inj hLen) f)

public theorem lookupV_append_head {V : Ty → Type} :
    (vsPre vsPost : List ((t : Ty) × V t)) → {t : Ty} → (x : V t) →
    lookupV (vsPre ++ ⟨t, x⟩ :: vsPost) t vsPre.length = some x
  | [], _, _, x => by
    dsimp only [List.nil_append, lookupV]
    rw [List.length_nil, ZeroPeel.listGet?_cons_zero_eq]; dsimp only
    rw [PassFlatKit.castTy_self]
  | _ :: rest, vsPost, _, x => by
    dsimp only [List.cons_append, List.length_cons, lookupV, listGet?]
    exact lookupV_append_head rest vsPost x

private theorem lookupV_pushTup_curs {vsBase : List ((t : Ty) × Val t)} :
    (stores : List AffStoreSpec) → (ss : List AffStream) → (hLen : ss.length = stores.length) →
    (f : AffStream → BitVec 64) → (k : Nat) → (hk : k < ss.length) →
    lookupV ((pushTup (mkAffCursVal stores ss hLen f) []) ++ vsBase) i64 (ss.length - 1 - k) =
      some (f ss[k])
  | [], [], _, _, _, hk => nomatch hk
  | _ :: rest, s :: restSs, hLen, f, k, hk => by
    dsimp only [List.map, mkAffCursVal, pushTup]
    have hApp := ZeroPeel.pushTup_append (mkAffCursVal rest restSs (Nat.succ.inj hLen) f)
      [] [⟨i64, f s⟩]
    rw [List.nil_append] at hApp
    rw [hApp, List.append_assoc, List.singleton_append]
    have hLenRest : (pushTup (mkAffCursVal rest restSs (Nat.succ.inj hLen) f) []).length =
        restSs.length := by
      rw [ZeroPeel.pushTup_length, List.length_nil, Nat.zero_add, List.length_map,
        Nat.succ.inj hLen]
    cases k with
    | zero =>
      rw [List.length_cons, Nat.sub_zero, Nat.add_sub_cancel]
      have hMid := lookupV_append_head (V := Val)
        (pushTup (mkAffCursVal rest restSs (Nat.succ.inj hLen) f) []) vsBase (t := i64) (f s)
      rw [hLenRest] at hMid
      exact hMid
    | succ k' =>
      rw [List.length_cons, show restSs.length + 1 - 1 - (k' + 1) = restSs.length - 1 - k' by omega]
      exact lookupV_pushTup_curs rest restSs (Nat.succ.inj hLen) f k' (by simp at hk; omega)

@[expose] public def PairCursOk (vs : List ((t : Ty) × Val t)) :
    {stores : List AffStoreSpec} → Tup (Arg K) (stores.map fun _ => i64) →
    List AffStream → (AffStream → BitVec 64) → Prop
  | [], (), [], _ => True
  | _ :: _, (a, as), s :: ss, f =>
    (∃ va : Arg Val i64, denoteArg vs a = some va ∧ va.val = f s) ∧
    PairCursOk vs as ss f
  | _, _, _, _ => False

private theorem pairCursOk_shift1 {vs vsOuter : List ((t : Ty) × Val t)}
    {t0 : Ty} (v0 : Val t0) :
    {stores : List AffStoreSpec} → {curs : Tup (Arg K) (stores.map fun _ => i64)} →
    {ss : List AffStream} → (hLen : ss.length = stores.length) → {f : AffStream → BitVec 64} →
    PairCursOk (vs ++ vsOuter) curs ss f →
    ∃ cursA : Tup (Arg Val) (stores.map fun _ => i64),
      denoteArgs (⟨t0, v0⟩ :: (vs ++ vsOuter)) (TFlatShiftKit.shiftTupAbove 0 1 curs) = some cursA ∧
      vals cursA = mkAffCursVal stores ss hLen f
  | [], (), [], _, _, _ => ⟨(), rfl, rfl⟩
  | _ :: _, (a, as), s :: restSs, hLen, f, ⟨⟨va, hda, hEq⟩, hRest⟩ => by
    obtain ⟨restA, hdRest, hValsRest⟩ :=
      pairCursOk_shift1 v0 (Nat.succ.inj hLen) hRest
    have hda' : denoteArg (⟨t0, v0⟩ :: (vs ++ vsOuter)) (shiftArgAbove 0 1 a) = some va :=
      (ZeroPeel.denoteArg_shiftArgAbove [] [⟨t0, v0⟩] (vs ++ vsOuter) a).trans hda
    refine ⟨(va, restA), ?_, ?_⟩
    · dsimp only [List.map, TFlatShiftKit.shiftTupAbove]
      rw [ZeroPeel.denoteArgs_cons_eq, hda', hdRest]
    · dsimp only [List.map, vals, mkAffCursVal]; rw [hEq, hValsRest]
  | [], _, _ :: _, hLen, _, _ => by simp at hLen
  | _ :: _, _, [], hLen, _, _ => by simp at hLen

private theorem pairForall_len {α β : Type} {R : α → β → Prop} :
    {xs : List α} → {ys : List β} → ZeroPeel.PairForall R xs ys → xs.length = ys.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [pairForall_len h]

private theorem mkAffStoreChain_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {s : AffStream} {ptr0 : BitVec 64} {ptrLvl u : Nat}
    {ls : List ((ts : List Ty) × Cont ts)} {vsOuter : List ((t : Ty) × Val t)}
    {cont : Nat → Nat → TFlat rs}
    (hk2 : 2 * s.k.toNat < 2 ^ 32) (hu4 : u ≤ 4) :
    ∀ (r rem : Nat) (vCur : BitVec 32) (curLvl : Nat) (vs : List ((t : Ty) × Val t))
      (mem : Mem 64),
      r + rem = u →
      ptrLvl < vs.length → curLvl < vs.length →
      lookupV (vs ++ vsOuter) i64 (vs.length - 1 - ptrLvl) = some ptr0 →
      lookupV (vs ++ vsOuter) i64 (vs.length - 1 - curLvl) = some (s.pairAt vCur) →
      vCur.toNat + 2 * rem * s.k.toNat < 2 ^ 32 →
      (∀ j < rem, storeOk mem i64 (ptr0 + BitVec.ofNat 64 (8 * (r + j)))) →
      (∀ (extra : List ((t : Ty) × Val t)) (curEndLvl : Nat),
        curEndLvl < (extra ++ vs).length →
        lookupV ((extra ++ vs) ++ vsOuter) i64 ((extra ++ vs).length - 1 - curEndLvl) =
          some (s.pairAt (vCur + BitVec.ofNat 32 (2 * rem * s.k.toNat))) →
        wp Γ Q X (denote Val Cont (cont (extra ++ vs).length curEndLvl)
            ((extra ++ vs) ++ vsOuter) ls)
          (mem.storeBytes (ptr0 + BitVec.ofNat 64 (8 * r)) (s.pairBytesSeq vCur rem))) →
      wp Γ Q X (denote Val Cont
          (mkAffStoreChain s.k ptrLvl r rem vs.length curLvl cont)
          (vs ++ vsOuter) ls) mem
  | r, 0, vCur, curLvl, vs, mem, _, _, hCurLt, _, hCur, _, _, hCont => by
    dsimp only [mkAffStoreChain]
    have h0 := hCont [] curLvl hCurLt (by simpa [BitVec.add_zero] using hCur)
    simpa [AffStream.pairBytesSeq, ZeroPeel.storeBytes_nil] using h0
  | r, rem + 1, vCur, curLvl, vs, mem, hSum, hPtrLt, hCurLt, hPtr, hCur, hNoWrap, hOk, hCont => by
    have hWrap2 : vCur.toNat + 2 * s.k.toNat < 2 ^ 32 := by
      have h1 : 2 * 1 * s.k.toNat ≤ 2 * (rem + 1) * s.k.toNat :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have afterAddr : ∀ (vs1 : List ((t : Ty) × Val t)) (addrVar : Arg K i64)
        (addrA : Arg Val i64),
        ptrLvl < vs1.length → curLvl < vs1.length →
        denoteArg (vs1 ++ vsOuter) addrVar = some addrA →
        addrA.val = ptr0 + BitVec.ofNat 64 (8 * r) →
        lookupV (vs1 ++ vsOuter) i64 (vs1.length - 1 - ptrLvl) = some ptr0 →
        lookupV (vs1 ++ vsOuter) i64 (vs1.length - 1 - curLvl) = some (s.pairAt vCur) →
        (∀ (extra : List ((t : Ty) × Val t)) (curEndLvl : Nat),
          curEndLvl < (extra ++ vs1).length →
          lookupV ((extra ++ vs1) ++ vsOuter) i64 ((extra ++ vs1).length - 1 - curEndLvl) =
            some (s.pairAt (vCur + BitVec.ofNat 32 (2 * (rem + 1) * s.k.toNat))) →
          wp Γ Q X (denote Val Cont (cont (extra ++ vs1).length curEndLvl)
              ((extra ++ vs1) ++ vsOuter) ls)
            (mem.storeBytes (ptr0 + BitVec.ofNat 64 (8 * r)) (s.pairBytesSeq vCur (rem + 1)))) →
        wp Γ Q X (denote Val Cont
          (TFlat.store (t := i64) (.var (vs1.length - 1 - curLvl)) addrVar
            (.let_ (op2 (.add i64) (.var (vs1.length - 1 - curLvl)) (.imm (affStep64 s.k)))
              (mkAffStoreChain s.k ptrLvl (r + 1) rem (vs1.length + 1) vs1.length cont)))
          (vs1 ++ vsOuter) ls) mem := by
      intro vs1 addrVar addrA hPtrLt1 hCurLt1 hdAddr hAddrEq hPtr1 hCur1 hCont1
      rw [ZeroPeel.denote_store_eq]
      have hVCur : denoteArg (vs1 ++ vsOuter)
          (.var (vs1.length - 1 - curLvl) : Arg K i64) = some (.var (s.pairAt vCur)) := by
        dsimp only [denoteArg]; rw [hCur1]
      rw [hVCur, hdAddr]; dsimp only; rw [wp_store]; rw [hAddrEq]; dsimp only [Arg.val]
      have hOk0 : storeOk mem i64 (ptr0 + BitVec.ofNat 64 (8 * r)) := by
        simpa using hOk 0 (Nat.zero_lt_succ rem)
      refine ⟨hOk0, ?_⟩
      let mem1 := storeMem mem i64 (ptr0 + BitVec.ofNat 64 (8 * r)) (s.pairAt vCur)
      dsimp only [op2]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq, hVCur]
      have hImmStep : denoteArg (vs1 ++ vsOuter) (.imm (affStep64 s.k) : Arg K i64) =
          some (.imm (affStep64 s.k)) := rfl
      rw [hImmStep, wp_let]; dsimp only [Op.wp]
      refine liftOp_add_args_wp (Or.inr rfl) (a := .var (s.pairAt vCur))
        (b := .imm (affStep64 s.k)) ?_
      dsimp only [Arg.val, pushTup]; rw [← List.cons_append]
      rw [affPairAt_add_step64 s vCur hk2 hWrap2]
      let vNext := vCur + 2#32 * s.k
      let vs2 := ⟨i64, s.pairAt vNext⟩ :: vs1
      have hLen2 : vs2.length = vs1.length + 1 := rfl
      have hPtr2 := lookupV_lvl_push (u := i64) (y := s.pairAt vNext) hPtrLt1 hPtr1
      have hCur2 : lookupV (vs2 ++ vsOuter) i64 (vs2.length - 1 - vs1.length) =
          some (s.pairAt vNext) := by
        dsimp only [vs2]; rw [hLen2, Nat.add_sub_cancel, Nat.sub_self]; rfl
      have hOkRest : ∀ j < rem, storeOk mem1 i64 (ptr0 + BitVec.ofNat 64 (8 * (r + 1 + j))) := by
        intro j hj
        rw [ZeroPeel.storeOk_storeMem_iff mem i64 (ptr0 + BitVec.ofNat 64 (8 * r))
          (s.pairAt vCur) hOk0]
        rw [show r + 1 + j = r + (j + 1) by omega]; exact hOk (j + 1) (Nat.succ_lt_succ hj)
      have hNoWrapNext : vNext.toNat + 2 * rem * s.k.toNat < 2 ^ 32 := by
        have h2k : (2#32 * s.k).toNat = 2 * s.k.toNat := by
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; simp [Nat.mod_eq_of_lt hk2]
        have hVNext : vNext.toNat = vCur.toNat + 2 * s.k.toNat := by
          dsimp only [vNext]; rw [BitVec.toNat_add, h2k, Nat.mod_eq_of_lt hWrap2]
        rw [hVNext]
        have hEqMul : 2 * s.k.toNat + 2 * rem * s.k.toNat = 2 * (rem + 1) * s.k.toNat := by
          have h21 : 2 * (rem + 1) = 2 + 2 * rem := by omega
          rw [h21, Nat.add_mul]
        omega
      change wp Γ Q X (denote Val Cont
        (mkAffStoreChain s.k ptrLvl (r + 1) rem (vs1.length + 1) vs1.length cont)
        (vs2 ++ vsOuter) ls) mem1
      rw [← hLen2]
      refine mkAffStoreChain_wp hk2 hu4 (r + 1) rem vNext vs1.length vs2 mem1 (by omega)
        (by rw [hLen2]; omega) (by rw [hLen2]; omega) hPtr2 hCur2 hNoWrapNext hOkRest ?_
      intro extra2 curEndLvl hEndLt hEndCur
      have hSeqLen : 8 + (s.pairBytesSeq vNext rem).length ≤ 2 ^ 64 := by
        rw [s.pairBytesSeq_length]; omega
      have hMemEq : mem1.storeBytes (ptr0 + BitVec.ofNat 64 (8 * (r + 1)))
          (s.pairBytesSeq vNext rem) =
          mem.storeBytes (ptr0 + BitVec.ofNat 64 (8 * r)) (s.pairBytesSeq vCur (rem + 1)) := by
        dsimp only [mem1, AffStream.pairBytesSeq]
        rw [show ptr0 + BitVec.ofNat 64 (8 * (r + 1)) =
            (ptr0 + BitVec.ofNat 64 (8 * r)) + BitVec.ofNat 64 8 by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]]
        exact storeMem_i64_prepend_bytes mem _ (s.pairAt vCur) (s.pairBytesSeq vNext rem) hSeqLen
      rw [hMemEq]
      have hVEnd : vNext + BitVec.ofNat 32 (2 * rem * s.k.toNat) =
          vCur + BitVec.ofNat 32 (2 * (rem + 1) * s.k.toNat) := by
        dsimp only [vNext]
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_add_mod]
        exact congrArg (· % 2 ^ 32) (by
          have h1 : (2 : Nat) % 2 ^ 32 = 2 := by decide
          have h2r : 2 * rem * s.k.toNat < 2 ^ 32 := by
            have hLe : 2 * rem ≤ 2 * (rem + 1) := by omega
            have hMul := Nat.mul_le_mul_right s.k.toNat hLe
            omega
          have h21 : 2 * (rem + 1) = 2 + 2 * rem := by omega
          rw [h1, Nat.mod_eq_of_lt h2r, h21, Nat.add_mul])
      rw [hVEnd] at hEndCur
      have hE := hCont1 (extra2 ++ [⟨i64, s.pairAt vNext⟩]) curEndLvl
        (by simp [vs2] at hEndLt ⊢; exact hEndLt) (by simpa [vs2, List.append_assoc] using hEndCur)
      simpa [vs2, List.append_assoc] using hE
    dsimp only [mkAffStoreChain]
    by_cases hr0 : r = 0
    · subst hr0; rw [ite_eq_left (by decide)]
      have hVP : denoteArg (vs ++ vsOuter) (.var (vs.length - 1 - ptrLvl) : Arg K i64) =
          some (.var ptr0) := by dsimp only [denoteArg]; rw [hPtr]
      exact afterAddr vs (.var (vs.length - 1 - ptrLvl)) (.var ptr0) hPtrLt hCurLt hVP
        (by dsimp only [Arg.val]; rw [Nat.mul_zero, BitVec.add_zero]) hPtr hCur hCont
    · rw [ite_eq_right (by simp [hr0])]
      dsimp only [op2]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
      have hVP : denoteArg (vs ++ vsOuter) (.var (vs.length - 1 - ptrLvl) : Arg K i64) =
          some (.var ptr0) := by dsimp only [denoteArg]; rw [hPtr]
      have hImm8 : denoteArg (vs ++ vsOuter) (.imm (BitVec.ofNat 64 (8 * r)) : Arg K i64) =
          some (.imm (BitVec.ofNat 64 (8 * r))) := rfl
      rw [hVP, hImm8, wp_let]; dsimp only [Op.wp]
      refine liftOp_add_args_wp (Or.inr rfl) (a := .var ptr0)
        (b := .imm (BitVec.ofNat 64 (8 * r))) ?_
      dsimp only [Arg.val, pushTup]; rw [← List.cons_append]
      let ptrR := ptr0 + BitVec.ofNat 64 (8 * r)
      let vs1 := ⟨i64, ptrR⟩ :: vs
      have hLen1 : vs1.length = vs.length + 1 := rfl
      have hPtr1 := lookupV_lvl_push (u := i64) (y := ptrR) hPtrLt hPtr
      have hCur1 := lookupV_lvl_push (u := i64) (y := ptrR) hCurLt hCur
      change wp Γ Q X (denote Val Cont
        (TFlat.store (t := i64) (.var (vs.length + 1 - 1 - curLvl)) (.var 0)
          (.let_ (op2 (.add i64) (.var (vs.length + 1 - 1 - curLvl)) (.imm (affStep64 s.k)))
            (mkAffStoreChain s.k ptrLvl (r + 1) rem (vs.length + 1 + 1) (vs.length + 1) cont)))
        (vs1 ++ vsOuter) ls) mem
      rw [← hLen1]
      refine afterAddr vs1 (.var 0) (.var ptrR) (by rw [hLen1]; omega) (by rw [hLen1]; omega)
        (denoteArg_var0 _ _) rfl hPtr1 hCur1 ?_
      intro extra1 curEndLvl hEndLt hEndCur
      have hE := hCont (extra1 ++ [⟨i64, ptrR⟩]) curEndLvl
        (by simp [vs1] at hEndLt ⊢; exact hEndLt) (by simpa [vs1, List.append_assoc] using hEndCur)
      simpa [vs1, List.append_assoc] using hE

private theorem emitAffineStreams_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {is32 : Bool} {u stepK i64Lvl : Nat} (hu1 : 1 ≤ u) (hu4 : u ≤ 4)
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {i64Val : BitVec 64} {i32Val : BitVec 32} {memOrig : Mem 64} :
    (stores : List AffStoreSpec) → (ss : List AffStream) →
    (hF2 : ZeroPeel.PairForall (AffStreamMatchesSpec vsOuter) ss stores) →
    (curIdx : Nat) → (vsLocal : List ((t : Ty) × Val t)) → (mem : Mem 64) →
    i64Lvl < vsLocal.length → curIdx + ss.length ≤ vsLocal.length →
    lookupV (vsLocal ++ vsOuter) i64 (vsLocal.length - 1 - i64Lvl) = some i64Val →
    (∀ (j : Nat) (hj : j < ss.length),
      lookupV (vsLocal ++ vsOuter) i64 (vsLocal.length - 1 - (curIdx + j)) =
        some (ss[j].pairAt (ss[j].valAt i32Val))) →
    (∀ s ∈ ss, (s.valAt i32Val).toNat + 2 * u * s.k.toNat < 2 ^ 32) →
    (∀ q, (mem.get? q).isSome = (memOrig.get? q).isSome) →
    (∀ s ∈ ss, ∀ r < u, storeOk memOrig i64 (s.ptr i64Val + BitVec.ofNat 64 (8 * r))) →
    ∀ (cont : (dEnd : Nat) → Tup (Arg K) (stores.map fun _ => i64) → TFlat rs),
    (∀ (extra : List ((t : Ty) × Val t)) (curs : Tup (Arg K) (stores.map fun _ => i64)),
      PairCursOk ((extra ++ vsLocal) ++ vsOuter) curs ss
        (fun s => s.pairAt (s.valAt (i32Val + BitVec.ofNat 32 (2 * u)))) →
      wp Γ Q X (denote Val Cont (cont (extra ++ vsLocal).length curs)
          ((extra ++ vsLocal) ++ vsOuter) ls)
        (applyAffWideStreamsMem mem i64Val i32Val (2 * u) ss)) →
    wp Γ Q X (denote Val Cont
      (emitAffineStreams is32 u stepK i64Lvl stores curIdx vsLocal.length cont)
      (vsLocal ++ vsOuter) ls) mem
  | [], [], .nil, _, vsLocal, mem, _, _, _, _, _, _, _, cont, hCont => by
    dsimp only [emitAffineStreams]
    simpa [applyAffWideStreamsMem] using hCont [] () trivial
  | st :: rest, sc :: restSc, .cons hM hRestF, curIdx, vsLocal, mem,
      hI64Lt, hCurLe, hI64V, hCurs, hNoW, hDom, hOkOrig, cont, hCont => by
    have hM0 := hM
    have hCurs0 := hCurs 0 (by simp)
    have hNoWS := hNoW sc (List.Mem.head _)
    have hk2 : 2 * sc.k.toNat < 2 ^ 32 := by
      have h1 : 2 * 1 * sc.k.toNat ≤ 2 * u * sc.k.toNat := Nat.mul_le_mul_right _ (by omega)
      omega
    have afterOff : ∀ (extraPre : List ((t : Ty) × Val t)) (idxVar : Arg K i64)
        (idxA : Arg Val i64),
        let vsL1 := extraPre ++ vsLocal
        i64Lvl < vsL1.length → curIdx + (sc :: restSc).length ≤ vsL1.length →
        denoteArg (vsL1 ++ vsOuter) idxVar = some idxA → idxA.val = i64Val + sc.oVal →
        lookupV (vsL1 ++ vsOuter) i64 (vsL1.length - 1 - i64Lvl) = some i64Val →
        (∀ (j : Nat) (hj : j < (sc :: restSc).length),
          lookupV (vsL1 ++ vsOuter) i64 (vsL1.length - 1 - (curIdx + j)) =
            some ((sc :: restSc)[j].pairAt ((sc :: restSc)[j].valAt i32Val))) →
        wp Γ Q X (denote Val Cont
          (TFlat.let_ (op2 (.shl i64) idxVar (.imm 2#64))
            (TFlat.let_ (op2 (.add i64) (tArgShift (vsL1.length + 1) st.base) (.var 0))
              (mkAffStoreChain st.k (vsL1.length + 1) 0 u (vsL1.length + 2) curIdx
                fun d2 nextCurLvl =>
                  emitAffineStreams is32 u stepK i64Lvl rest (curIdx + 1) d2
                    fun dEnd restArgs =>
                      cont dEnd (.var (dEnd - 1 - nextCurLvl), restArgs))))
          (vsL1 ++ vsOuter) ls) mem := by
      intro extraPre idxVar idxA vsL1 hI64_1 hCur1 hdIdx hIdxVal hI64V1 hCurs1
      have hLen1 : vsLocal.length ≤ vsL1.length := by simp [vsL1]
      dsimp only [op2]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq, hdIdx]
      have hImm2 : denoteArg (vsL1 ++ vsOuter) (.imm 2#64 : Arg K i64) = some (.imm 2#64) := rfl
      rw [hImm2, wp_let]; dsimp only [Op.wp]
      refine liftOp_shl64_args_wp (a := idxA) (s := 2#64) ?_
      dsimp only [pushTup]
      let shVal : BitVec 64 := (i64Val + sc.oVal) <<< 2
      have hShEq : idxA.val <<< ((2#64 : BitVec 64).toNat % 64) = shVal := by
        rw [hIdxVal]; rfl
      rw [hShEq]
      let vsL2 := ⟨i64, shVal⟩ :: vsL1
      have hLen2 : vsL2.length = vsL1.length + 1 := rfl
      rw [← List.cons_append]
      rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
      have hdBase : denoteArg (vsL2 ++ vsOuter) (tArgShift (vsL1.length + 1) st.base) =
          some sc.baseA := by
        rw [← hLen2]
        simpa [tArgShift] using
          (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vsL2 vsOuter st.base).trans hM0.1
      have hV0_2 : denoteArg (vsL2 ++ vsOuter) (.var 0 : Arg K i64) = some (.var shVal) :=
        denoteArg_var0 _ _
      rw [hdBase, hV0_2, wp_let]; dsimp only [Op.wp]
      refine liftOp_add_args_wp (Or.inr rfl) (a := sc.baseA) (b := (.var shVal : Arg Val i64)) ?_
      dsimp only [pushTup]
      let ptr0 := sc.ptr i64Val
      have hPtrEq : sc.baseA.val + (Arg.var shVal : Arg Val i64).val = ptr0 := rfl
      rw [hPtrEq]
      let vsL3 := ⟨i64, ptr0⟩ :: vsL2
      have hLen3 : vsL3.length = vsL1.length + 2 := by simp [vsL3, vsL2]
      have hPtr3 : lookupV (vsL3 ++ vsOuter) i64 (vsL3.length - 1 - (vsL1.length + 1)) =
          some ptr0 := by
        dsimp only [vsL3]
        rw [hLen3, show vsL1.length + 2 - 1 - (vsL1.length + 1) = 0 by omega]; rfl
      have hCur3 : lookupV (vsL3 ++ vsOuter) i64 (vsL3.length - 1 - curIdx) =
          some (sc.pairAt (sc.valAt i32Val)) := by
        have h0 := hCurs1 0 (by simp)
        rw [Nat.add_zero] at h0
        simpa [vsL3, vsL2] using lookupV_lvl_push2 (u1 := i64) (y1 := ptr0) (u2 := i64)
          (y2 := shVal) (by simp at hCur1; omega) h0
      have hOkCur : ∀ j < u, storeOk mem i64 (ptr0 + BitVec.ofNat 64 (8 * (0 + j))) := by
        intro j hj; rw [Nat.zero_add]
        rw [ZeroPeel.storeOk_iff_forall_mem]
        intro b hb; rw [hDom]
        exact (ZeroPeel.storeOk_iff_forall_mem memOrig i64 _).1
          (hOkOrig sc (List.Mem.head _) j hj) b hb
      have hKSt : st.k = sc.k := hM0.2.2.1.symm
      rw [← List.cons_append]
      change wp Γ Q X (denote Val Cont
        (mkAffStoreChain st.k (vsL1.length + 1) 0 u (vsL1.length + 2) curIdx fun d2 nextCurLvl =>
          emitAffineStreams is32 u stepK i64Lvl rest (curIdx + 1) d2 fun dEnd restArgs =>
            cont dEnd (.var (dEnd - 1 - nextCurLvl), restArgs))
        (vsL3 ++ vsOuter) ls) mem
      rw [hKSt, ← hLen3]
      refine mkAffStoreChain_wp hk2 hu4 0 u (sc.valAt i32Val) curIdx vsL3 mem (Nat.zero_add u)
        (by rw [hLen3]; omega) (by rw [hLen3]; simp at hCur1; omega) hPtr3 hCur3 hNoWS hOkCur ?_
      intro extra1 nextCurLvl hNextLt hNextCur
      rw [Nat.mul_zero, BitVec.add_zero]
      have hMem1Eq : mem.storeBytes ptr0 (sc.pairBytesSeq (sc.valAt i32Val) u) =
          mem.storeBytes (sc.ptr i64Val) (sc.wideBytes i32Val (2 * u)) := by
        rw [sc.pairBytesSeq_eq_wideBytes i32Val u]
      rw [hMem1Eq]
      let mem1 := mem.storeBytes (sc.ptr i64Val) (sc.wideBytes i32Val (2 * u))
      let vsMid := extra1 ++ vsL3
      have hMidLen : vsL1.length + 2 ≤ vsMid.length := by simp [vsMid, hLen3]
      have hI64_mid : lookupV (vsMid ++ vsOuter) i64 (vsMid.length - 1 - i64Lvl) =
          some i64Val := by
        have hI64_3 := lookupV_lvl_push2 (u1 := i64) (y1 := ptr0) (u2 := i64) (y2 := shVal)
          hI64_1 hI64V1
        exact lookupV_lvl_append extra1 (by rw [hLen3]; omega) (by simpa [vsL3, vsL2] using hI64_3)
      have hCurs_mid : ∀ (j : Nat) (hj : j < restSc.length),
          lookupV (vsMid ++ vsOuter) i64 (vsMid.length - 1 - ((curIdx + 1) + j)) =
            some (restSc[j].pairAt (restSc[j].valAt i32Val)) := by
        intro j hj
        have hj' : j + 1 < (sc :: restSc).length := by simp; omega
        have hC := hCurs1 (j + 1) hj'
        rw [show curIdx + (j + 1) = (curIdx + 1) + j by omega] at hC
        have hC3 := lookupV_lvl_push2 (u1 := i64) (y1 := ptr0) (u2 := i64) (y2 := shVal)
          (by simp at hCur1; omega) hC
        exact lookupV_lvl_append extra1 (by rw [hLen3]; simp at hCur1; omega)
          (by simpa [vsL3, vsL2] using hC3)
      have hDom1 : ∀ q, (mem1.get? q).isSome = (memOrig.get? q).isSome := by
        intro q
        rw [← hDom q]
        have hBLen : (sc.wideBytes i32Val (2 * u)).length = 4 * (2 * u) :=
          sc.wideBytes_length i32Val (2 * u)
        refine storeBytes_preserves_dom mem (sc.ptr i64Val) _ (fun j hj => ?_) q
        rw [hBLen] at hj
        have hj8 : j / 8 < u := by omega
        have hOkR := hOkCur (j / 8) hj8
        rw [Nat.zero_add] at hOkR
        have hm := (ZeroPeel.storeOk_iff_forall_mem mem i64 _).1 hOkR (j % 8)
          (Nat.mod_lt _ (by decide))
        have hSplit : 8 * (j / 8) + j % 8 = j := by omega
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add, hSplit] at hm
      refine emitAffineStreams_wp hu1 hu4 rest restSc hRestF (curIdx + 1) vsMid mem1
        (by omega) (by simp at hCur1; omega) hI64_mid hCurs_mid
        (fun s hs => hNoW s (List.Mem.tail _ hs)) hDom1
        (fun s hs r hr => hOkOrig s (List.Mem.tail _ hs) r hr) _ ?_
      intro extra2 restArgs hRestCurs
      let vsEnd := extra2 ++ vsMid
      have hNextCur' : lookupV (vsEnd ++ vsOuter) i64 (vsEnd.length - 1 - nextCurLvl) =
          some (sc.pairAt (sc.valAt (i32Val + BitVec.ofNat 32 (2 * u)))) := by
        have hEqV : sc.valAt i32Val + BitVec.ofNat 32 (2 * u * sc.k.toNat) =
            sc.valAt (i32Val + BitVec.ofNat 32 (2 * u)) := by
          rw [affStream_valAt_add, BitVec.ofNat_mul, BitVec.mul_comm]
          have hNatK : BitVec.ofNat 32 sc.k.toNat = sc.k := by
            apply BitVec.eq_of_toNat_eq; simp
          rw [hNatK]
        rw [← hEqV]
        exact lookupV_lvl_append extra2 hNextLt hNextCur
      have hdNext : denoteArg (vsEnd ++ vsOuter)
          (.var (vsEnd.length - 1 - nextCurLvl) : Arg K i64) =
          some (.var (sc.pairAt (sc.valAt (i32Val + BitVec.ofNat 32 (2 * u))))) := by
        dsimp only [denoteArg]; rw [hNextCur']
      have hPairAll : PairCursOk (stores := st :: rest) (vsEnd ++ vsOuter)
          ((Arg.var (vsEnd.length - 1 - nextCurLvl) : Arg K i64), restArgs) (sc :: restSc)
          (fun s => s.pairAt (s.valAt (i32Val + BitVec.ofNat 32 (2 * u)))) := by
        dsimp only [List.map, PairCursOk]; exact ⟨⟨_, hdNext, rfl⟩, hRestCurs⟩
      let extraAll := extra2 ++ extra1 ++ [⟨i64, ptr0⟩, ⟨i64, shVal⟩] ++ extraPre
      have hAppEq : extraAll ++ vsLocal ++ vsOuter = extra2 ++ vsMid ++ vsOuter := by
        dsimp only [vsMid, vsL3, vsL2, vsL1, extraAll]; simp [List.append_assoc]
      have hAppLen : (extraAll ++ vsLocal).length = extra2.length + vsMid.length := by
        dsimp only [vsMid, vsL3, vsL2, vsL1, extraAll]; simp [List.length_append]
      have hE := hCont extraAll (.var (vsEnd.length - 1 - nextCurLvl), restArgs)
        (by
          have hP := hPairAll
          simpa only [vsEnd, List.append_assoc, ← hAppEq] using hP)
      rw [hAppLen, hAppEq] at hE
      simpa only [vsEnd, List.length_append, applyAffWideStreamsMem, mem1] using hE
    dsimp only [emitAffineStreams]
    cases hOff : st.off? with
    | none =>
      have hO : sc.oVal = 0#64 := by
        have hm2 := hM0.2.1; dsimp only [ZeroPeel.offVal] at hm2; rw [hOff] at hm2
        exact (Option.some.inj hm2).symm
      have hD64 : denoteArg (vsLocal ++ vsOuter) (.var (vsLocal.length - 1 - i64Lvl) : Arg K i64) =
          some (.var i64Val) := by dsimp only [denoteArg]; rw [hI64V]
      exact afterOff [] (.var (vsLocal.length - 1 - i64Lvl)) (.var i64Val)
        hI64Lt hCurLe hD64 (by dsimp only [Arg.val]; rw [hO, BitVec.add_zero]) hI64V hCurs
    | some off =>
      have hOffArg : ∃ aOff : Arg Val i64, denoteArg vsOuter off = some aOff ∧
          aOff.val = sc.oVal := by
        have hm2 := hM0.2.1; dsimp only [ZeroPeel.offVal] at hm2; rw [hOff] at hm2
        exact Option.map_eq_some_iff.mp hm2
      obtain ⟨aOff, hdOffA, haOffVal⟩ := hOffArg
      dsimp only [op2]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
      have hD64 : denoteArg (vsLocal ++ vsOuter) (.var (vsLocal.length - 1 - i64Lvl) : Arg K i64) =
          some (.var i64Val) := by dsimp only [denoteArg]; rw [hI64V]
      have hOffSh : denoteArg (vsLocal ++ vsOuter) (tArgShift vsLocal.length off) = some aOff := by
        simpa [tArgShift] using
          (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vsLocal vsOuter off).trans hdOffA
      rw [hD64, hOffSh, wp_let]; dsimp only [Op.wp]
      refine liftOp_add_args_wp (Or.inr rfl) (a := .var i64Val) (b := aOff) ?_
      dsimp only [pushTup]; rw [← List.cons_append]
      let extraPre : List ((t : Ty) × Val t) := [⟨i64, i64Val + aOff.val⟩]
      let vsL1 := extraPre ++ vsLocal
      have hLen1 : vsL1.length = vsLocal.length + 1 := rfl
      have hI64V1 : lookupV (vsL1 ++ vsOuter) i64 (vsL1.length - 1 - i64Lvl) = some i64Val := by
        simpa [vsL1, extraPre] using
          lookupV_lvl_push (u := i64) (y := i64Val + aOff.val) hI64Lt hI64V
      have hCurs1 : ∀ (j : Nat) (hj : j < (sc :: restSc).length),
          lookupV (vsL1 ++ vsOuter) i64 (vsL1.length - 1 - (curIdx + j)) =
            some ((sc :: restSc)[j].pairAt ((sc :: restSc)[j].valAt i32Val)) :=
        fun j hj => by
          simpa [vsL1, extraPre] using
            lookupV_lvl_push (u := i64) (y := i64Val + aOff.val) (by omega) (hCurs j hj)
      rw [← hLen1]
      exact afterOff extraPre (.var 0) (.var (i64Val + aOff.val))
        (by rw [hLen1]; omega) (by rw [hLen1]; omega) (denoteArg_var0 _ _)
        (by change i64Val + aOff.val = i64Val + sc.oVal; rw [haOffVal]) hI64V1 hCurs1

@[expose] public def affAdd :
    {is32 : Bool} → Val (affIvTy is32) → Val (affIvTy is32) → Val (affIvTy is32)
  | true => fun (a b : BitVec 32) => a + b
  | false => fun (a b : BitVec 64) => a + b

@[expose] public def affSub :
    {is32 : Bool} → Val (affIvTy is32) → Val (affIvTy is32) → Val (affIvTy is32)
  | true => fun (a b : BitVec 32) => a - b
  | false => fun (a b : BitVec 64) => a - b

@[expose] public def affUge : {is32 : Bool} → Val (affIvTy is32) → Val (affIvTy is32) → Bool
  | true => CmpOp.uge.evalBits
  | false => CmpOp.uge.evalBits

public theorem affIv_liftOp_add {is32 : Bool}
    {a b : Arg Val (affIvTy is32)} {K : Tup Val [affIvTy is32] → Prop}
    (hK : K (affAdd a.val b.val, ())) :
    OpCode.wp (OpCode.add (affIvTy is32)) (vals (a, b, ())) K := by
  cases is32 with
  | true => dsimp only [affAdd] at hK; exact liftOp_add_args_wp (Or.inl rfl) hK
  | false => dsimp only [affAdd] at hK; exact liftOp_add_args_wp (Or.inr rfl) hK

public theorem affIv_liftOp_sub {is32 : Bool}
    {a b : Arg Val (affIvTy is32)} {K : Tup Val [affIvTy is32] → Prop}
    (hK : K (affSub a.val b.val, ())) :
    OpCode.wp (OpCode.sub (affIvTy is32)) (vals (a, b, ())) K := by
  cases is32 with
  | true => dsimp only [affSub] at hK; exact liftOp_sub_args_wp (Or.inl rfl) hK
  | false => dsimp only [affSub] at hK; exact liftOp_sub_args_wp (Or.inr rfl) hK

public theorem affIv_liftOp_cmp_uge {is32 : Bool} {hM : Ty.bool = (affIvTy is32).mask}
    {a b : Arg Val (affIvTy is32)} {K : Tup Val [.bool] → Prop}
    (hK : K (affUge a.val b.val, ())) :
    OpCode.wp (OpCode.cmp .uge (affIvTy is32) .bool hM) (vals (a, b, ())) K := by
  cases is32 with
  | true => dsimp only [affUge] at hK; exact liftOp_cmp_args_wp (Or.inl rfl) hK
  | false => dsimp only [affUge] at hK; exact liftOp_cmp_args_wp (Or.inr rfl) hK

private theorem affIv_add_imm {is32 : Bool} (x bnd : Val (affIvTy is32)) (k : Nat)
    (hk : k < 2 ^ 32)
    (hBnd : (ZeroPeel.loopVal64 is32 x).toNat + k ≤ (ZeroPeel.loopVal64 is32 bnd).toNat) :
    (ZeroPeel.loopVal64 is32 (affAdd x (affImm is32 k))).toNat =
      (ZeroPeel.loopVal64 is32 x).toNat + k ∧
    ZeroPeel.loopVal32 is32 (affAdd x (affImm is32 k)) =
      ZeroPeel.loopVal32 is32 x + BitVec.ofNat 32 k := by
  cases is32 with
  | true =>
    change BitVec 32 at x bnd
    dsimp only [ZeroPeel.loopVal64, ZeroPeel.loopVal32, affAdd, affImm] at hBnd ⊢
    simp only [BitVec.toNat_setWidth] at hBnd ⊢
    have hMod : ∀ z : BitVec 32, z.toNat % 2 ^ 64 = z.toNat := fun z =>
      Nat.mod_eq_of_lt (Nat.lt_trans z.isLt (Nat.pow_lt_pow_right (by decide) (by decide)))
    rw [hMod x, hMod bnd] at hBnd
    have hxlt : (x + BitVec.ofNat 32 k).toNat = x.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hBnd bnd.isLt)]
    rw [hMod _, hMod x, hxlt]
    exact ⟨rfl, trivial⟩
  | false =>
    change BitVec 64 at x bnd
    dsimp only [ZeroPeel.loopVal64, ZeroPeel.loopVal32, affAdd, affImm] at hBnd ⊢
    have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (Nat.pow_lt_pow_right (by decide) (by decide))
    have hSum : (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hBnd bnd.isLt)]
    exact ⟨hSum, bvW_setWidth32_add (Or.inr rfl) x bnd k hBnd⟩

private theorem affIv_sub_uge {is32 : Bool} (bnd x : Val (affIvTy is32))
    (k : Nat) (hk : k < 2 ^ 32)
    (hLe : (ZeroPeel.loopVal64 is32 x).toNat ≤ (ZeroPeel.loopVal64 is32 bnd).toNat)
    (hc : affUge (affSub bnd x) (affImm is32 k) = true) :
    k ≤ (ZeroPeel.loopVal64 is32 bnd).toNat - (ZeroPeel.loopVal64 is32 x).toNat := by
  cases is32 with
  | true =>
    change BitVec 32 at x bnd
    dsimp only [ZeroPeel.loopVal64, affUge, affSub, affImm] at hLe hc ⊢
    simp only [BitVec.toNat_setWidth] at hLe ⊢
    have hMod : ∀ z : BitVec 32, z.toNat % 2 ^ 64 = z.toNat := fun z =>
      Nat.mod_eq_of_lt (Nat.lt_trans z.isLt (Nat.pow_lt_pow_right (by decide) (by decide)))
    rw [hMod x, hMod bnd] at hLe ⊢
    have hc' : (BitVec.ofNat 32 k).toNat ≤ (bnd - x).toNat := by
      dsimp only [CmpOp.evalBits] at hc
      exact of_decide_eq_true (by unfold BitVec.ule at hc; exact hc)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hLe)] at hc'
    exact hc'
  | false =>
    change BitVec 64 at x bnd
    dsimp only [ZeroPeel.loopVal64, affUge, affSub, affImm] at hLe hc ⊢
    have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (Nat.pow_lt_pow_right (by decide) (by decide))
    have hc' : (BitVec.ofNat 64 k).toNat ≤ (bnd - x).toNat := by
      dsimp only [CmpOp.evalBits] at hc
      exact of_decide_eq_true (by unfold BitVec.ule at hc; exact hc)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64,
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hLe)] at hc'
    exact hc'

private theorem affIv_diff_val32 {is32 : Bool} (init i' bnd : Val (affIvTy is32))
    (h1 : (ZeroPeel.loopVal64 is32 init).toNat ≤ (ZeroPeel.loopVal64 is32 i').toNat)
    (h2 : (ZeroPeel.loopVal64 is32 i').toNat ≤ (ZeroPeel.loopVal64 is32 bnd).toNat) :
    ZeroPeel.loopVal32 is32 i' = ZeroPeel.loopVal32 is32 init +
      BitVec.ofNat 32 ((ZeroPeel.loopVal64 is32 i').toNat -
        (ZeroPeel.loopVal64 is32 init).toNat) := by
  cases is32 with
  | true =>
    change BitVec 32 at init i' bnd
    dsimp only [ZeroPeel.loopVal64, ZeroPeel.loopVal32] at h1 h2 ⊢
    simp only [BitVec.toNat_setWidth] at h1 ⊢
    have hMod : ∀ z : BitVec 32, z.toNat % 2 ^ 64 = z.toNat := fun z =>
      Nat.mod_eq_of_lt (Nat.lt_trans z.isLt (Nat.pow_lt_pow_right (by decide) (by decide)))
    rw [hMod init, hMod i'] at h1 ⊢
    apply BitVec.eq_of_toNat_eq
    have hdlt : i'.toNat - init.toNat < 2 ^ 32 := by have := i'.isLt; omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdlt,
      Nat.mod_eq_of_lt (by have := i'.isLt; omega)]; omega
  | false =>
    change BitVec 64 at init i' bnd
    dsimp only [ZeroPeel.loopVal64, ZeroPeel.loopVal32] at h1 h2 ⊢
    have hIEq : i' = init + BitVec.ofNat 64 (i'.toNat - init.toNat) := by
      apply BitVec.eq_of_toNat_eq
      have hdlt : i'.toNat - init.toNat < 2 ^ 64 := by have := i'.isLt; omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdlt,
        Nat.mod_eq_of_lt (by have := i'.isLt; omega)]; omega
    have hSw := bvW_setWidth32_add (Or.inr rfl) init bnd (i'.toNat - init.toNat) (by omega)
    exact (by simpa [← hIEq] using hSw)

private theorem runAffScalarMem_step_is32 {is32 : Bool}
    {bndVal : Val (affIvTy is32)} {ss : List AffStream}
    {JLoop : Cont [affIvTy is32]}
    (hStep : ∀ (i' : Val (affIvTy is32)) (m' : Mem 64),
      (ZeroPeel.loopVal64 is32 i').toNat < (ZeroPeel.loopVal64 is32 bndVal).toNat →
      JLoop (i', ()) m' →
      AffScalarChainOk m' (ZeroPeel.loopVal64 is32 i') (ZeroPeel.loopVal32 is32 i') ss ∧
      JLoop (ZeroPeel.incLoopVal is32 i', ())
        (applyAffScalarChain m' (ZeroPeel.loopVal64 is32 i') (ZeroPeel.loopVal32 is32 i') ss))
    (iVal : Val (affIvTy is32)) (m : Mem 64) (hJ : JLoop (iVal, ()) m)
    (k : Nat)
    (hk : k ≤ (ZeroPeel.loopVal64 is32 bndVal).toNat - (ZeroPeel.loopVal64 is32 iVal).toNat)
    (hLen : 4 * k ≤ 2 ^ 64)
    (hPair : ss.Pairwise (fun a b => ByteDisj (a.ptr (ZeroPeel.loopVal64 is32 iVal)) (4 * k)
      (b.ptr (ZeroPeel.loopVal64 is32 iVal)) (4 * k))) :
    (∀ s ∈ ss, ∀ j < k,
      storeOk m i32 (s.ptr (ZeroPeel.loopVal64 is32 iVal) + BitVec.ofNat 64 (4 * j))) ∧
    JLoop (affAdd iVal (affImm is32 k), ())
      (applyAffWideStreamsMem m (ZeroPeel.loopVal64 is32 iVal)
        (ZeroPeel.loopVal32 is32 iVal) k ss) := by
  cases is32 with
  | true =>
    change BitVec 32 at iVal; dsimp only [affIvTy, i32, Val] at bndVal
    dsimp only [ZeroPeel.loopVal64, ZeroPeel.loopVal32, affAdd, affImm] at hk hPair ⊢
    simp only [BitVec.toNat_setWidth] at hk
    have hMod : ∀ z : BitVec 32, z.toNat % 2 ^ 64 = z.toNat := fun z =>
      Nat.mod_eq_of_lt (Nat.lt_trans z.isLt (Nat.pow_lt_pow_right (by decide) (by decide)))
    rw [hMod bndVal, hMod iVal] at hk
    have hStep' : ∀ (i' : BitVec 32) (m' : Mem 64), i'.toNat < bndVal.toNat → JLoop (i', ()) m' →
        AffScalarChainOk m' (ZeroPeel.bv64OfW i') (i'.setWidth 32) ss ∧
        JLoop (i' + BitVec.ofNat 32 1, ())
          (applyAffScalarChain m' (ZeroPeel.bv64OfW i') (i'.setWidth 32) ss) := by
      intro i' m' hi' hJ'
      have hi64 : (i'.setWidth 64).toNat < (bndVal.setWidth 64).toNat := by
        simp only [BitVec.toNat_setWidth]; rw [hMod i', hMod bndVal]; exact hi'
      exact hStep i' m' hi64 hJ'
    exact runAffScalarMem_step_w (Or.inl rfl) hStep' iVal m hJ k hk hLen hPair
  | false =>
    change BitVec 64 at iVal; dsimp only [affIvTy, i64, Val] at bndVal
    dsimp only [ZeroPeel.loopVal64, ZeroPeel.loopVal32, affAdd, affImm] at hk hPair ⊢
    have hStep' : ∀ (i' : BitVec 64) (m' : Mem 64), i'.toNat < bndVal.toNat → JLoop (i', ()) m' →
        AffScalarChainOk m' (ZeroPeel.bv64OfW i') (i'.setWidth 32) ss ∧
        JLoop (i' + BitVec.ofNat 64 1, ())
          (applyAffScalarChain m' (ZeroPeel.bv64OfW i') (i'.setWidth 32) ss) := by
      intro i' m' hi' hJ'
      have hS := hStep i' m' hi' hJ'
      rwa [ZeroPeel.bv64OfW_64]
    have hPair' : ss.Pairwise (fun a b => ByteDisj (a.ptr (ZeroPeel.bv64OfW iVal)) (4 * k)
        (b.ptr (ZeroPeel.bv64OfW iVal)) (4 * k)) := by
      refine hPair.imp (fun {a b} h => ?_)
      rwa [ZeroPeel.bv64OfW_64]
    have hR := runAffScalarMem_step_w (Or.inr rfl) hStep' iVal m hJ k hk hLen hPair'
    refine ⟨fun s hs j hj => ?_, ?_⟩
    · have hO := hR.1 s hs j hj; rwa [ZeroPeel.bv64OfW_64] at hO
    · have hJ' := hR.2; rwa [ZeroPeel.bv64OfW_64] at hJ'

public theorem mkAffineWideBody_iter_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (is32 : Bool) {u : Nat} (hu1 : 1 ≤ u) (hu4 : u ≤ 4)
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {bound : Arg K (affIvTy is32)} {bndA : Arg Val (affIvTy is32)}
    (hdBnd : denoteArg vsOuter bound = some bndA)
    {stores : List AffStoreSpec} {ss : List AffStream}
    (hF2 : ZeroPeel.PairForall (AffStreamMatchesSpec vsOuter) ss stores)
    (hLenSt : ss.length = stores.length)
    {JLoop : Cont [affIvTy is32]} {initA : Arg Val (affIvTy is32)}
    (hStep : ∀ (i' : Val (affIvTy is32)) (m' : Mem 64),
      (ZeroPeel.loopVal64 is32 i').toNat < (ZeroPeel.loopVal64 is32 bndA.val).toNat →
      JLoop (i', ()) m' →
      AffScalarChainOk m' (ZeroPeel.loopVal64 is32 i') (ZeroPeel.loopVal32 is32 i') ss ∧
      JLoop (ZeroPeel.incLoopVal is32 i', ())
        (applyAffScalarChain m' (ZeroPeel.loopVal64 is32 i') (ZeroPeel.loopVal32 is32 i') ss))
    (hNoCarry : ∀ s ∈ ss,
      (s.valAt (ZeroPeel.loopVal32 is32 initA.val)).toNat +
        ((ZeroPeel.loopVal64 is32 bndA.val).toNat -
          (ZeroPeel.loopVal64 is32 initA.val).toNat) * s.k.toNat < 2 ^ 32)
    (hInvDisj : ∀ (i' : Val (affIvTy is32)),
      (ZeroPeel.loopVal64 is32 initA.val).toNat ≤ (ZeroPeel.loopVal64 is32 i').toNat →
      (ZeroPeel.loopVal64 is32 i').toNat + 2 * u ≤ (ZeroPeel.loopVal64 is32 bndA.val).toNat →
      ss.Pairwise (fun a b => ByteDisj (a.ptr (ZeroPeel.loopVal64 is32 i')) (4 * (2 * u))
        (b.ptr (ZeroPeel.loopVal64 is32 i')) (4 * (2 * u)))) :
    let Inv : Nat → Tup Val (affWideSig is32 stores) → Mem 64 → Prop := fun n xs m' =>
      let i' : Val (affIvTy is32) := xs.fst
      (ZeroPeel.loopVal64 is32 initA.val).toNat ≤ (ZeroPeel.loopVal64 is32 i').toNat ∧
      (ZeroPeel.loopVal64 is32 i').toNat ≤ (ZeroPeel.loopVal64 is32 bndA.val).toNat ∧
      n = (ZeroPeel.loopVal64 is32 bndA.val).toNat - (ZeroPeel.loopVal64 is32 i').toNat ∧
      xs.snd = mkAffCursVal stores ss hLenSt
        (fun s => s.pairAt (s.valAt (ZeroPeel.loopVal32 is32 i'))) ∧
      JLoop (i', ()) m'
    ∀ (JWide : Cont (affWideSig is32 stores)) (n : Nat)
      (xs : Tup Val (affWideSig is32 stores)) (m' : Mem 64),
      (∀ n' xs' m'', n' < n → Inv n' xs' m'' → JWide xs' m'') →
      Inv n xs m' →
      wp Γ Q X (denote Val Cont (mkAffineWideBody is32 bound stores u) (pushTup xs vsOuter)
        (⟨affWideSig is32 stores, JWide⟩ :: ⟨[affIvTy is32], JLoop⟩ :: ls)) m' := by
  intro Inv JWide n xs m' ih ⟨hInitLe, hLe, hn, hCursEq, hJL⟩
  rcases xs with ⟨i', cursVal⟩
  dsimp only at hInitLe hLe hn hCursEq hJL; subst hn; subst hCursEq
  let curs0Val := mkAffCursVal stores ss hLenSt
    (fun s => s.pairAt (s.valAt (ZeroPeel.loopVal32 is32 i')))
  let xs0 : Tup Val (affIvTy is32 :: stores.map fun _ => i64) := (i', curs0Val)
  let vs0 : List ((t : Ty) × Val t) :=
    pushTup (as := affIvTy is32 :: stores.map fun _ => i64) xs0 []
  have hVs0Len : vs0.length = 1 + stores.length := by
    dsimp only [vs0]; rw [ZeroPeel.pushTup_length]; simp; omega
  have hVs0Eq : pushTup xs0 vsOuter = vs0 ++ vsOuter := by
    dsimp only [vs0]
    simpa [List.nil_append] using ZeroPeel.pushTup_append xs0 [] vsOuter
  have hI0 : lookupV (vs0 ++ vsOuter) (affIvTy is32) (vs0.length - 1 - 0) = some i' := by
    dsimp only [vs0, xs0, pushTup]
    have hApp := ZeroPeel.pushTup_append curs0Val [] [⟨affIvTy is32, i'⟩]
    rw [List.nil_append] at hApp
    rw [hApp]
    rw [List.length_append, ZeroPeel.pushTup_length, List.length_nil, Nat.zero_add,
      List.length_singleton, List.length_map, Nat.sub_zero, Nat.add_sub_cancel,
      List.append_assoc, List.singleton_append]
    have hL : (pushTup curs0Val []).length = stores.length := by
      dsimp only [curs0Val]; rw [ZeroPeel.pushTup_length, List.length_nil, Nat.zero_add,
        List.length_map]
    rw [← hL]
    exact lookupV_append_head (pushTup curs0Val []) vsOuter i'
  have hCurs0 : ∀ (j : Nat) (hj : j < ss.length),
      lookupV (vs0 ++ vsOuter) i64 (vs0.length - 1 - (1 + j)) =
        some (ss[j].pairAt (ss[j].valAt (ZeroPeel.loopVal32 is32 i'))) := by
    intro j hj
    dsimp only [vs0, xs0, curs0Val, pushTup]
    have hApp := ZeroPeel.pushTup_append (mkAffCursVal stores ss hLenSt
      (fun s => s.pairAt (s.valAt (ZeroPeel.loopVal32 is32 i')))) [] [⟨affIvTy is32, i'⟩]
    rw [List.nil_append] at hApp
    rw [hApp]
    rw [List.length_append, ZeroPeel.pushTup_length, List.length_nil, Nat.zero_add,
      List.length_singleton, List.length_map, ← hLenSt,
      show (ss.length + 1) - 1 - (1 + j) = ss.length - 1 - j by omega,
      List.append_assoc, List.singleton_append]
    exact lookupV_pushTup_curs stores ss hLenSt _ j hj
  let JWide' : Cont (affIvTy is32 :: stores.map fun _ => i64) := fun y m'' => JWide y m''
  change wp Γ Q X (denote Val Cont (mkAffineWideBody is32 bound stores u) (pushTup xs0 vsOuter)
    (⟨affIvTy is32 :: stores.map fun _ => i64, JWide'⟩ :: ⟨[affIvTy is32], JLoop⟩ :: ls)) m'
  rw [hVs0Eq]
  dsimp only [mkAffineWideBody, affWideSig, op2]; rw [← hVs0Len]
  rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
  have hBndSh : denoteArg (vs0 ++ vsOuter) (tArgShift vs0.length bound) = some bndA := by
    simpa [tArgShift] using (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vs0 vsOuter bound).trans
      hdBnd
  have hVI0 : denoteArg (vs0 ++ vsOuter) (.var (vs0.length - 1 - 0) : Arg K (affIvTy is32)) =
      some (.var i') := by dsimp only [denoteArg]; rw [hI0]
  rw [hBndSh, hVI0, wp_let]; dsimp only [Op.wp]
  refine affIv_liftOp_sub (a := bndA) (b := (.var i' : Arg Val (affIvTy is32))) ?_
  rw [show (Arg.var i' : Arg Val (affIvTy is32)).val = i' from rfl]
  let rem := affSub bndA.val i'
  let vs1 := ⟨affIvTy is32, rem⟩ :: vs0
  have hLen1 : vs1.length = vs0.length + 1 := rfl
  dsimp only [pushTup]
  rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq, denoteArg_var0]
  dsimp only [denoteArg]
  rw [← List.cons_append, wp_let]; dsimp only [Op.wp]
  refine affIv_liftOp_cmp_uge (a := (.var rem : Arg Val (affIvTy is32)))
    (b := (.imm (affImm is32 (2 * u)) : Arg Val (affIvTy is32))) ?_
  rw [show (Arg.var rem : Arg Val (affIvTy is32)).val = rem from rfl,
    show (Arg.imm (affImm is32 (2 * u)) : Arg Val (affIvTy is32)).val =
      affImm is32 (2 * u) from rfl]
  let cStep := affUge rem (affImm is32 (2 * u))
  let vs2 := ⟨Ty.bool, cStep⟩ :: vs1
  have hLen2 : vs2.length = vs0.length + 2 := by simp [vs2, vs1]
  dsimp only [pushTup]
  change wp Γ Q X (denote Val Cont (.jnz (.var 0) _ _) (⟨Ty.bool, cStep⟩ :: (vs1 ++ vsOuter)) _) m'
  rw [ZeroPeel.denote_jnz_eq, denoteArg_var0]
  rw [show (⟨Ty.bool, cStep⟩ :: (vs1 ++ vsOuter)) = vs2 ++ vsOuter from rfl]
  dsimp only; rw [wp_jnz]
  rw [show (Arg.var cStep : Arg Val Ty.bool).val = cStep from rfl]
  have hI2 : lookupV (vs2 ++ vsOuter) (affIvTy is32) (vs2.length - 1 - 0) = some i' :=
    lookupV_lvl_push2 (u1 := Ty.bool) (y1 := cStep) (u2 := affIvTy is32) (y2 := rem)
      (by omega) hI0
  have hCurs2 : ∀ (j : Nat) (hj : j < ss.length),
      lookupV (vs2 ++ vsOuter) i64 (vs2.length - 1 - (1 + j)) =
        some (ss[j].pairAt (ss[j].valAt (ZeroPeel.loopVal32 is32 i'))) :=
    fun j hj => lookupV_lvl_push2 (u1 := Ty.bool) (y1 := cStep) (u2 := affIvTy is32) (y2 := rem)
      (by omega) (hCurs0 j hj)
  constructor
  · intro hcTrue
    have hcTrue' : affUge (affSub bndA.val i') (affImm is32 (2 * u)) = true := hcTrue
    have hRemGe : 2 * u ≤ (ZeroPeel.loopVal64 is32 bndA.val).toNat -
        (ZeroPeel.loopVal64 is32 i').toNat :=
      affIv_sub_uge bndA.val i' (2 * u) (by omega) hLe hcTrue'
    have hLenBnd : 4 * (2 * u) ≤ 2 ^ 64 := by omega
    obtain ⟨hOkSc, hJPostSc⟩ :=
      runAffScalarMem_step_is32 hStep i' m' hJL (2 * u) hRemGe hLenBnd
        (hInvDisj i' hInitLe (by omega))
    have hSumLe : (ZeroPeel.loopVal64 is32 i').toNat + 2 * u ≤
        (ZeroPeel.loopVal64 is32 bndA.val).toNat := by omega
    have hOkWide : ∀ s ∈ ss, ∀ r < u,
        storeOk m' i64 (s.ptr (ZeroPeel.loopVal64 is32 i') + BitVec.ofNat 64 (8 * r)) := by
      intro s hs r hr
      exact ZeroPeel.storeOk_split_8 m' i32 (s.ptr (ZeroPeel.loopVal64 is32 i')) u 2
        rfl (by decide) (fun j hj => hOkSc s hs j (by omega)) r hr
    have hNoW : ∀ s ∈ ss, (s.valAt (ZeroPeel.loopVal32 is32 i')).toNat + 2 * u * s.k.toNat <
        2 ^ 32 := by
      intro s hs
      have hNC := hNoCarry s hs
      let done := (ZeroPeel.loopVal64 is32 i').toNat -
        (ZeroPeel.loopVal64 is32 initA.val).toNat
      have hL32 : ZeroPeel.loopVal32 is32 i' =
          ZeroPeel.loopVal32 is32 initA.val + BitVec.ofNat 32 done :=
        affIv_diff_val32 initA.val i' bndA.val hInitLe hLe
      rw [hL32, affStream_valAt_add]
      have hProd : (done + 2 * u) * s.k.toNat ≤
          ((ZeroPeel.loopVal64 is32 bndA.val).toNat -
            (ZeroPeel.loopVal64 is32 initA.val).toNat) * s.k.toNat :=
        Nat.mul_le_mul_right _ (by omega)
      have hk1 : 1 ≤ s.k.toNat := Nat.pos_of_ne_zero (fun h0 => s.hkNe (BitVec.eq_of_toNat_eq h0))
      have hDoneK : done * s.k.toNat < 2 ^ 32 := by
        have hD2 : done * s.k.toNat ≤ (done + 2 * u) * s.k.toNat :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hDoneLt : done < 2 ^ 32 := by
        have hD1 : done ≤ done * s.k.toNat := Nat.le_mul_of_pos_right done hk1
        omega
      have hKDone : (s.k * BitVec.ofNat 32 done).toNat = done * s.k.toNat := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDoneLt,
          Nat.mul_comm, Nat.mod_eq_of_lt hDoneK]
      rw [BitVec.toNat_add, hKDone, Nat.mod_eq_of_lt (by
        have hD2 : done * s.k.toNat ≤ (done + 2 * u) * s.k.toNat :=
          Nat.mul_le_mul_right _ (by omega)
        omega)]
      rw [Nat.add_mul] at hProd; omega
    have afterEmit : ∀ (vs3 : List ((t : Ty) × Val t)) (i64Lvl : Nat),
        vs0.length + 2 ≤ vs3.length → i64Lvl < vs3.length →
        lookupV (vs3 ++ vsOuter) (affIvTy is32) (vs3.length - 1 - 0) = some i' →
        lookupV (vs3 ++ vsOuter) i64 (vs3.length - 1 - i64Lvl) =
          some (ZeroPeel.loopVal64 is32 i') →
        (∀ (j : Nat) (hj : j < ss.length),
          lookupV (vs3 ++ vsOuter) i64 (vs3.length - 1 - (1 + j)) =
            some (ss[j].pairAt (ss[j].valAt (ZeroPeel.loopVal32 is32 i')))) →
        wp Γ Q X (denote Val Cont
          (emitAffineStreams is32 u (2 * u) i64Lvl stores 1 vs3.length fun dEnd nextCurs =>
            TFlat.let_ (op2 (.add (affIvTy is32)) (.var (dEnd - 1 - 0))
                (.imm (affImm is32 (2 * u))))
              (.jump (ts := affIvTy is32 :: stores.map fun _ => i64) 0
                (.var 0, TFlatShiftKit.shiftTupAbove 0 1 nextCurs)))
          (vs3 ++ vsOuter)
          (⟨affIvTy is32 :: stores.map fun _ => i64, JWide'⟩ ::
            ⟨[affIvTy is32], JLoop⟩ :: ls)) m' := by
      intro vs3 i64Lvl hLen3 hI64Lt3 hI3 hI64_3 hCurs3
      refine emitAffineStreams_wp hu1 hu4 stores ss hF2 1 vs3 m' hI64Lt3 (by omega) hI64_3 hCurs3
        hNoW (fun _ => rfl) hOkWide _ ?_
      intro extra nextCurs hPairCurs
      let vsEnd := extra ++ vs3
      have hIEnd : lookupV (vsEnd ++ vsOuter) (affIvTy is32) (vsEnd.length - 1 - 0) = some i' :=
        lookupV_lvl_append extra (by omega) hI3
      dsimp only [op2]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
      have hVI : denoteArg (vsEnd ++ vsOuter) (.var (vsEnd.length - 1 - 0) : Arg K (affIvTy is32)) =
          some (.var i') := by dsimp only [denoteArg]; rw [hIEnd]
      have hImmStep : denoteArg (vsEnd ++ vsOuter)
          (.imm (affImm is32 (2 * u)) : Arg K (affIvTy is32)) =
          some (.imm (affImm is32 (2 * u))) := rfl
      rw [hVI, hImmStep, wp_let]; dsimp only [Op.wp]
      refine affIv_liftOp_add (a := .var i') (b := .imm (affImm is32 (2 * u))) ?_
      rw [show (Arg.var i' : Arg Val (affIvTy is32)).val = i' from rfl,
        show (Arg.imm (affImm is32 (2 * u)) : Arg Val (affIvTy is32)).val =
          affImm is32 (2 * u) from rfl]
      let iNext := affAdd i' (affImm is32 (2 * u))
      have hAddStep := affIv_add_imm i' bndA.val (2 * u) (by omega) hSumLe
      dsimp only [pushTup]
      rw [hAddStep.2.symm] at hPairCurs
      obtain ⟨cursA, hdCursA, hValsCursA⟩ := pairCursOk_shift1 iNext hLenSt hPairCurs
      rw [ZeroPeel.denote_jump_eq, ZeroPeel.denoteArgs_cons_eq, denoteArg_var0]
      rw [show (⟨affIvTy is32, affAdd i' (affImm is32 (2 * u))⟩ :: (vsEnd ++ vsOuter)) =
        ⟨affIvTy is32, iNext⟩ :: (extra ++ vs3 ++ vsOuter) from by simp [vsEnd, iNext]]
      rw [hdCursA, lookupL_0]; dsimp only; rw [wp_jump]; dsimp only [vals]
      rw [hValsCursA]
      refine ih ((ZeroPeel.loopVal64 is32 bndA.val).toNat - (ZeroPeel.loopVal64 is32 iNext).toNat)
        (iNext, mkAffCursVal stores ss hLenSt
          (fun s => s.pairAt (s.valAt (ZeroPeel.loopVal32 is32 iNext)))) _ ?_ ?_
      · rw [hAddStep.1]; omega
      · refine ⟨by rw [hAddStep.1]; omega, by rw [hAddStep.1]; exact hSumLe, rfl, rfl, hJPostSc⟩
    cases is32 with
    | true =>
      rw [ite_eq_left rfl]; dsimp only [op1]
      rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_singleton_eq]
      change lookupV (vs2 ++ vsOuter) i32 (vs2.length - 1 - 0) = some i' at hI2
      have hVI2 : denoteArg (vs2 ++ vsOuter) (.var (vs2.length - 1 - 0) : Arg K i32) =
          some (.var i') := by dsimp only [denoteArg]; rw [hI2]
      rw [hLen2] at hVI2
      rw [hVI2, wp_let]; dsimp only [Op.wp]
      refine liftOp_zext32_wp (a := .var i') ?_
      dsimp only [Arg.val, pushTup]; rw [← List.cons_append]
      let vs3 := ⟨i64, i'.setWidth 64⟩ :: vs2
      have hLen3 : vs3.length = vs0.length + 3 := by simp [vs3, hLen2]
      have hI3 := lookupV_lvl_push (u := i64) (y := i'.setWidth 64) (by rw [hLen2]; omega) hI2
      have hI64_3 : lookupV (vs3 ++ vsOuter) i64 (vs3.length - 1 - (vs0.length + 2)) =
          some (ZeroPeel.loopVal64 true i') := by
        dsimp only [vs3]; rw [hLen3, show vs0.length + 3 - 1 - (vs0.length + 2) = 0 by omega]; rfl
      have hCurs3 : ∀ (j : Nat) (hj : j < ss.length),
          lookupV (vs3 ++ vsOuter) i64 (vs3.length - 1 - (1 + j)) =
            some (ss[j].pairAt (ss[j].valAt (ZeroPeel.loopVal32 true i'))) :=
        fun j hj => lookupV_lvl_push (u := i64) (y := i'.setWidth 64) (by rw [hLen2]; omega)
          (hCurs2 j hj)
      simpa only [op2, hLen3] using afterEmit vs3 (vs0.length + 2) (by rw [hLen3]; omega)
        (by rw [hLen3]; omega) hI3 hI64_3 hCurs3
    | false =>
      rw [ite_eq_right (by decide)]
      change lookupV (vs2 ++ vsOuter) i64 (vs2.length - 1 - 0) = some i' at hI2
      simpa only [op2, hLen2] using afterEmit vs2 0 (by rw [hLen2]; omega) (by rw [hLen2]; omega)
        hI2 hI2 hCurs2
  · intro _
    have hVI2 : denoteArg (vs2 ++ vsOuter) (.var (vs2.length - 1 - 0) : Arg K (affIvTy is32)) =
        some (.var i') := by dsimp only [denoteArg]; rw [hI2]
    rw [hLen2] at hVI2
    rw [ZeroPeel.denote_jump_eq, ZeroPeel.denoteArgs_singleton_eq, lookupL_1, hVI2]
    dsimp only; rw [wp_jump]; exact hJL

/-! ## Section 4b: `mkAffPairChecks_wp` & `mkAffStreamBounds_wp` -/

@[expose] public def AffIntervalBound (vsLocal vsOuter : List ((t : Ty) × Val t))
    (lh : Nat × Nat) (lt : BitVec 64 × Nat) : Prop :=
  lh.1 < vsLocal.length ∧ lh.2 < vsLocal.length ∧ lt.1.toNat + lt.2 < 2 ^ 64 ∧
  lookupV (vsLocal ++ vsOuter) i64 (vsLocal.length - 1 - lh.1) = some lt.1 ∧
  lookupV (vsLocal ++ vsOuter) i64 (vsLocal.length - 1 - lh.2) = some (lt.1 + BitVec.ofNat 64 lt.2)

@[expose] public def AffIntervalEntry (vsLocal vsOuter : List ((t : Ty) × Val t))
    (init64 rem64 : BitVec 64) (lh : Nat × Nat) (entry : AffStream × BitVec 64 × Nat) : Prop :=
  let (sc, lo, tot) := entry
  AffIntervalBound vsLocal vsOuter lh (lo, tot) ∧ lo = sc.ptr init64 ∧ tot = 4 * rem64.toNat

private theorem affIntervalBound_push {vsLocal vsOuter : List ((t : Ty) × Val t)}
    {lh : Nat × Nat} {lt : BitVec 64 × Nat} {t : Ty} (v : Val t)
    (h : AffIntervalBound vsLocal vsOuter lh lt) :
    AffIntervalBound (⟨t, v⟩ :: vsLocal) vsOuter lh lt := by
  rcases h with ⟨h1, h2, hno, hl1, hl2⟩
  refine ⟨by rw [List.length_cons]; omega, by rw [List.length_cons]; omega, hno, ?_, ?_⟩
  · rw [List.length_cons, List.cons_append,
      show vsLocal.length + 1 - 1 - lh.1 = (vsLocal.length - 1 - lh.1) + 1 by omega]
    exact hl1
  · rw [List.length_cons, List.cons_append,
      show vsLocal.length + 1 - 1 - lh.2 = (vsLocal.length - 1 - lh.2) + 1 by omega]
    exact hl2

private theorem affIntervalBound_append {vsOuter : List ((t : Ty) × Val t)}
    (extra : List ((t : Ty) × Val t)) {vsLocal : List ((t : Ty) × Val t)}
    {lh : Nat × Nat} {lt : BitVec 64 × Nat}
    (h : AffIntervalBound vsLocal vsOuter lh lt) :
    AffIntervalBound (extra ++ vsLocal) vsOuter lh lt := by
  induction extra with
  | nil => exact h
  | cons x _ ih => rw [List.cons_append]; exact affIntervalBound_push x.2 ih

private theorem affIntervalEntry_push {vsLocal vsOuter : List ((t : Ty) × Val t)}
    {init64 rem64 : BitVec 64} {lh : Nat × Nat} {entry : AffStream × BitVec 64 × Nat}
    {t : Ty} (v : Val t) (h : AffIntervalEntry vsLocal vsOuter init64 rem64 lh entry) :
    AffIntervalEntry (⟨t, v⟩ :: vsLocal) vsOuter init64 rem64 lh entry :=
  ⟨affIntervalBound_push v h.1, h.2⟩

private theorem affPairForall_entry_push {vsLocal vsOuter : List ((t : Ty) × Val t)}
    {init64 rem64 : BitVec 64} {ivs : List (Nat × Nat)}
    {done : List (AffStream × BitVec 64 × Nat)} {t : Ty} (v : Val t)
    (h : ZeroPeel.PairForall (AffIntervalEntry vsLocal vsOuter init64 rem64) ivs done) :
    ZeroPeel.PairForall (AffIntervalEntry (⟨t, v⟩ :: vsLocal) vsOuter init64 rem64) ivs done := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (affIntervalEntry_push v ha) ih

private theorem affPairForall_entry_append {vsOuter : List ((t : Ty) × Val t)}
    {init64 rem64 : BitVec 64} {ivs : List (Nat × Nat)}
    {done : List (AffStream × BitVec 64 × Nat)} (extra : List ((t : Ty) × Val t))
    {vsLocal : List ((t : Ty) × Val t)}
    (h : ZeroPeel.PairForall (AffIntervalEntry vsLocal vsOuter init64 rem64) ivs done) :
    ZeroPeel.PairForall (AffIntervalEntry (extra ++ vsLocal) vsOuter init64 rem64) ivs done := by
  induction extra with
  | nil => exact h
  | cons x _ ih => rw [List.cons_append]; exact affPairForall_entry_push x.2 ih

private theorem affIntervalBound_uniq {vsLocal vsOuter : List ((t : Ty) × Val t)} {lh : Nat × Nat}
    {lt1 lt2 : BitVec 64 × Nat} (h1 : AffIntervalBound vsLocal vsOuter lh lt1)
    (h2 : AffIntervalBound vsLocal vsOuter lh lt2) : lt1 = lt2 := by
  have hlo : lt1.1 = lt2.1 := by
    have h := h1.2.2.2.1; rw [h2.2.2.2.1] at h; exact (Option.some.inj h).symm
  have hhi : lt1.1 + BitVec.ofNat 64 lt1.2 = lt2.1 + BitVec.ofNat 64 lt2.2 := by
    have h := h1.2.2.2.2; rw [h2.2.2.2.2] at h; exact (Option.some.inj h).symm
  rw [hlo] at hhi
  have hnat := congrArg BitVec.toNat hhi
  have hL1 := h1.2.2.1; have hL2 := h2.2.2.1
  have hlt1 : lt1.2 < 2 ^ 64 := by omega
  have hlt2 : lt2.2 < 2 ^ 64 := by omega
  have hS1 : lt2.1.toNat + lt1.2 < 2 ^ 64 := by rw [← hlo]; exact hL1
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hS1,
    Nat.mod_eq_of_lt hL2] at hnat
  exact Prod.ext hlo (by omega)

private theorem affPairwise_of_allIdxPairs {α β : Type} {P : α → β → Prop} {R : β → β → Prop}
    {xs : List α} {ys : List β} (hF : ZeroPeel.PairForall P xs ys)
    (hAll : ∀ p ∈ allIdxPairs xs, ∀ bx by_, P p.1 bx → P p.2 by_ → R bx by_) :
    ys.Pairwise R := by
  induction hF with
  | nil => exact .nil
  | @cons x y xs' ys' hP _ ih =>
    rw [List.pairwise_cons]
    refine ⟨fun y' hy' => ?_, ih (fun p hp => hAll p (List.mem_append_right _ hp))⟩
    have exX : ∀ {as bs} (hf : ZeroPeel.PairForall P as bs) {b}, b ∈ bs → ∃ a ∈ as, P a b := by
      intro as bs hf b hb
      induction hf with
      | nil => cases hb
      | cons ha _ ih2 =>
        cases hb with
        | head => exact ⟨_, List.Mem.head _, ha⟩
        | tail _ hb' => obtain ⟨a', ha', hpa⟩ := ih2 hb'; exact ⟨a', List.Mem.tail _ ha', hpa⟩
    obtain ⟨x', hx', hPx'⟩ := exX (by assumption) hy'
    exact hAll (x, x') (List.mem_append_left _ (List.mem_map.mpr ⟨x', hx', rfl⟩)) y y' hP hPx'

private theorem affPairwise_reverse {α : Type} {R : α → α → Prop} (hSymm : ∀ a b, R a b → R b a) :
    (xs : List α) → xs.reverse.Pairwise R → xs.Pairwise R
  | [], _ => .nil
  | x :: xs, h => by
    rw [List.reverse_cons, List.pairwise_append] at h
    rw [List.pairwise_cons]
    refine ⟨fun y hy => ?_, affPairwise_reverse hSymm xs h.1⟩
    exact hSymm y x (h.2.2 y (List.mem_reverse.mpr hy) x List.mem_cons_self)

private theorem affPairwise_map_spec {α β : Type} {f : α → β} {S : α → Prop}
    {R : α → α → Prop} {Q : β → β → Prop}
    (hMap : ∀ a b, S a → S b → R a b → Q (f a) (f b)) :
    (xs : List α) → (∀ x ∈ xs, S x) → xs.Pairwise R → (xs.map f).Pairwise Q
  | [], _, _ => .nil
  | x :: xs, hS, hP => by
    rw [List.pairwise_cons] at hP
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun y hy => ?_,
      affPairwise_map_spec hMap xs (fun z hz => hS z (List.Mem.tail _ hz)) hP.2⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact hMap x z (hS x (List.Mem.head _)) (hS z (List.Mem.tail _ hz)) (hP.1 z hz)

private theorem affAllIdxPairs_mem {α : Type} {xs : List α} {p : α × α} (hp : p ∈ allIdxPairs xs) :
    p.1 ∈ xs ∧ p.2 ∈ xs := by
  induction xs with
  | nil => cases hp
  | cons x xs ih =>
    dsimp only [allIdxPairs] at hp; rw [List.mem_append] at hp
    rcases hp with hmap | hrest
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmap
      exact ⟨List.Mem.head _, List.Mem.tail _ hy⟩
    · obtain ⟨h1, h2⟩ := ih hrest
      exact ⟨List.Mem.tail _ h1, List.Mem.tail _ h2⟩

private theorem affIntervalEntry_done_spec {vsLocal vsOuter : List ((t : Ty) × Val t)}
    {init64 rem64 : BitVec 64} {ivs : List (Nat × Nat)}
    {done : List (AffStream × BitVec 64 × Nat)}
    (hDone : ZeroPeel.PairForall (AffIntervalEntry vsLocal vsOuter init64 rem64) ivs done) :
    ∀ e ∈ done, e.2.1 = e.1.ptr init64 ∧ e.2.2 = 4 * rem64.toNat ∧
      e.2.1.toNat + e.2.2 < 2 ^ 64 := by
  induction hDone with
  | nil => intro _ h; cases h
  | cons ha _ ih =>
    intro e he; cases he with
    | head => exact ⟨ha.2.1, ha.2.2, ha.1.2.2.1⟩
    | tail _ ht => exact ih e ht

public theorem lookupV_append_extra {V : Ty → Type} (vsExtra vsOuter : List ((t : Ty) × V t))
    (t : Ty) (idx : Nat) :
    lookupV (vsExtra ++ vsOuter) t (vsExtra.length + idx) = lookupV vsOuter t idx := by
  induction vsExtra with
  | nil => simp
  | cons _ rest ih =>
    dsimp only [List.length_cons, List.cons_append]
    rw [show rest.length + 1 + idx = (rest.length + idx) + 1 by omega]
    exact ih

private theorem mkAffPairChecks_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {is32 : Bool} {initArg : Arg K (affIvTy is32)} {initA : Arg Val (affIvTy is32)}
    {vsOuter : List ((t : Ty) × Val t)} {lsAll : List ((ts : List Ty) × Cont ts)}
    {JLoop : Cont [affIvTy is32]} (hL1 : lookupL lsAll [affIvTy is32] 1 = some JLoop)
    (hdInit : denoteArg vsOuter initArg = some initA) (hm : Mem 64)
    (hJInit : JLoop (initA.val, ()) hm) :
    (pairs : List ((Nat × Nat) × (Nat × Nat))) → (vsLocal : List ((t : Ty) × Val t)) →
    (hEntries : ∀ p ∈ pairs, (∃ lt1, AffIntervalBound vsLocal vsOuter p.1 lt1) ∧
      (∃ lt2, AffIntervalBound vsLocal vsOuter p.2 lt2)) →
    (cont : Nat → TFlat rs) →
    (hCont : ∀ (extra : List ((t : Ty) × Val t)),
      (∀ p ∈ pairs, ∀ lt1 lt2, AffIntervalBound (extra ++ vsLocal) vsOuter p.1 lt1 →
        AffIntervalBound (extra ++ vsLocal) vsOuter p.2 lt2 → ByteDisj lt1.1 lt1.2 lt2.1 lt2.2) →
      wp Γ Q X (denote Val Cont (cont (extra ++ vsLocal).length)
        (extra ++ vsLocal ++ vsOuter) lsAll) hm) →
    wp Γ Q X (denote Val Cont (mkAffPairChecks is32 initArg pairs vsLocal.length cont)
      (vsLocal ++ vsOuter) lsAll) hm
  | [], vsLocal, _, cont, hCont => by
    dsimp only [mkAffPairChecks]
    exact hCont [] (fun _ h => nomatch h)
  | ((loA, hiA), (loB, hiB)) :: rest, vsLocal, hEntries, cont, hCont => by
    obtain ⟨⟨⟨lA, tA⟩, hEA⟩, ⟨⟨lB, tB⟩, hEB⟩⟩ := hEntries _ (List.Mem.head _)
    obtain ⟨h1A, h2A, hnoA, hvLoA, hvHiA⟩ := hEA
    obtain ⟨h1B, h2B, hnoB, hvLoB, hvHiB⟩ := hEB
    dsimp only at h1A h2A h1B h2B
    dsimp only [mkAffPairChecks, op2]
    rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
    have hVHiA : denoteArg (vsLocal ++ vsOuter) (.var (vsLocal.length - 1 - hiA) : Arg K i64) =
        some (.var (lA + BitVec.ofNat 64 tA)) := by dsimp only [denoteArg]; rw [hvHiA]
    have hVLoB : denoteArg (vsLocal ++ vsOuter) (.var (vsLocal.length - 1 - loB) : Arg K i64) =
        some (.var lB) := by dsimp only [denoteArg]; rw [hvLoB]
    rw [hVHiA, hVLoB, wp_let]; dsimp only [Op.wp]
    refine liftOp_cmp_args_wp (Or.inr rfl) (o := .ule) (a := .var _) (b := .var _) ?_
    rw [show (Arg.var (lA + BitVec.ofNat 64 tA) : Arg Val i64).val =
        lA + BitVec.ofNat 64 tA from rfl,
      show (Arg.var lB : Arg Val i64).val = lB from rfl]
    let c1 := CmpOp.ule.evalBits (lA + BitVec.ofNat 64 tA) lB
    dsimp only [pushTup]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
    have hVHiB : denoteArg (⟨Ty.bool, c1⟩ :: (vsLocal ++ vsOuter))
        (.var (vsLocal.length - hiB) : Arg K i64) =
        some (.var (lB + BitVec.ofNat 64 tB)) := by
      rw [show vsLocal.length - hiB = (vsLocal.length - 1 - hiB) + 1 by omega]
      dsimp only [denoteArg]; rw [lookupV_cons_succ, hvHiB]
    have hVLoA : denoteArg (⟨Ty.bool, c1⟩ :: (vsLocal ++ vsOuter))
        (.var (vsLocal.length - loA) : Arg K i64) = some (.var lA) := by
      rw [show vsLocal.length - loA = (vsLocal.length - 1 - loA) + 1 by omega]
      dsimp only [denoteArg]; rw [lookupV_cons_succ, hvLoA]
    rw [hVHiB, hVLoA, wp_let]; dsimp only [Op.wp]
    refine liftOp_cmp_args_wp (Or.inr rfl) (o := .ule) (a := .var _) (b := .var _) ?_
    rw [show (Arg.var (lB + BitVec.ofNat 64 tB) : Arg Val i64).val =
        lB + BitVec.ofNat 64 tB from rfl,
      show (Arg.var lA : Arg Val i64).val = lA from rfl]
    let c2 := CmpOp.ule.evalBits (lB + BitVec.ofNat 64 tB) lA
    dsimp only [pushTup]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq,
      denoteArg_var1, denoteArg_var0, wp_let]; dsimp only [Op.wp]
    refine liftOp_or_wp (a := .var c1) (b := .var c2) ?_
    rw [show (Arg.var c1 : Arg Val Ty.bool).val = c1 from rfl,
      show (Arg.var c2 : Arg Val Ty.bool).val = c2 from rfl]
    let pre3 : List ((t : Ty) × Val t) :=
      [⟨Ty.bool, c1 || c2⟩, ⟨Ty.bool, c2⟩, ⟨Ty.bool, c1⟩]
    let vsL3 := pre3 ++ vsLocal
    dsimp only [pushTup]
    rw [ZeroPeel.denote_jnz_eq, denoteArg_var0]
    rw [show (⟨Ty.bool, c1 || c2⟩ :: ⟨Ty.bool, c2⟩ :: ⟨Ty.bool, c1⟩ :: (vsLocal ++ vsOuter)) =
      vsL3 ++ vsOuter from rfl]
    dsimp only; rw [wp_jnz]
    rw [show (Arg.var (c1 || c2) : Arg Val Ty.bool).val = (c1 || c2) from rfl]
    have hLen3 : vsL3.length = vsLocal.length + 3 := by simp [vsL3, pre3]
    constructor
    · intro hDisjTrue
      change wp Γ Q X (denote Val Cont (mkAffPairChecks is32 initArg rest (vsLocal.length + 3) cont)
        (vsL3 ++ vsOuter) lsAll) hm
      rw [← hLen3]
      have push3 : ∀ {lh lt}, AffIntervalBound vsLocal vsOuter lh lt →
          AffIntervalBound vsL3 vsOuter lh lt := affIntervalBound_append pre3
      refine mkAffPairChecks_wp hL1 hdInit hm hJInit rest vsL3 ?_ cont ?_
      · intro p hp
        obtain ⟨⟨lt1, h1⟩, ⟨lt2, h2⟩⟩ := hEntries p (List.Mem.tail _ hp)
        exact ⟨⟨lt1, push3 h1⟩, ⟨lt2, push3 h2⟩⟩
      · intro extraRest hRestDisj
        let extraAll := extraRest ++ pre3
        have hEqAll : extraAll ++ vsLocal = extraRest ++ vsL3 := by
          simp [extraAll, vsL3, List.append_assoc]
        have hContAll := hCont extraAll (fun p hp lt1 lt2 hb1 hb2 => ?_)
        · simpa only [hEqAll, List.append_assoc] using hContAll
        · rw [hEqAll] at hb1 hb2
          cases hp with
          | head =>
            have hEA : AffIntervalBound (extraRest ++ vsL3) vsOuter (loA, hiA) (lA, tA) :=
              affIntervalBound_append extraRest (push3 ⟨h1A, h2A, hnoA, hvLoA, hvHiA⟩)
            have hEB : AffIntervalBound (extraRest ++ vsL3) vsOuter (loB, hiB) (lB, tB) :=
              affIntervalBound_append extraRest (push3 ⟨h1B, h2B, hnoB, hvLoB, hvHiB⟩)
            have hE1 : lt1 = (lA, tA) := affIntervalBound_uniq hb1 hEA
            have hE2 : lt2 = (lB, tB) := affIntervalBound_uniq hb2 hEB
            rw [hE1, hE2]
            have hSepNat : (lA + BitVec.ofNat 64 tA).toNat ≤ lB.toNat ∨
                (lB + BitVec.ofNat 64 tB).toNat ≤ lA.toNat := by
              simp only [Bool.or_eq_true] at hDisjTrue
              rcases hDisjTrue with hc1 | hc2
              · left; dsimp only [c1, CmpOp.evalBits] at hc1
                exact of_decide_eq_true (by unfold BitVec.ule at hc1; exact hc1)
              · right; dsimp only [c2, CmpOp.evalBits] at hc2
                exact of_decide_eq_true (by unfold BitVec.ule at hc2; exact hc2)
            have htALt : tA < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hnoA
            have htBLt : tB < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hnoB
            have hHiA : (lA + BitVec.ofNat 64 tA).toNat = lA.toNat + tA := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htALt,
                Nat.mod_eq_of_lt hnoA]
            have hHiB : (lB + BitVec.ofNat 64 tB).toNat = lB.toNat + tB := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htBLt,
                Nat.mod_eq_of_lt hnoB]
            rw [hHiA, hHiB] at hSepNat
            exact byteDisj_of_intervals hnoA hnoB hSepNat
          | tail _ hp' => exact hRestDisj p hp' lt1 lt2 hb1 hb2
    · intro _
      have hInitSh : denoteArg (vsL3 ++ vsOuter) (tArgShift (vsLocal.length + 3) initArg) =
          some initA := by
        rw [← hLen3]
        simpa [tArgShift] using (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vsL3 vsOuter
          initArg).trans hdInit
      rw [ZeroPeel.denote_jump_eq, ZeroPeel.denoteArgs_singleton_eq, hL1, hInitSh]
      dsimp only; rw [wp_jump]; exact hJInit

public theorem mkAffStreamBounds_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {is32 : Bool} {initArg : Arg K (affIvTy is32)} {initA : Arg Val (affIvTy is32)}
    {vsOuter : List ((t : Ty) × Val t)} {lsAll : List ((ts : List Ty) × Cont ts)}
    {JLoop : Cont [affIvTy is32]} {rem64Lvl init64Lvl : Nat} {init64 rem64 : BitVec 64}
    (hL1 : lookupL lsAll [affIvTy is32] 1 = some JLoop)
    (hdInit : denoteArg vsOuter initArg = some initA) (hm : Mem 64)
    (hJInit : JLoop (initA.val, ()) hm) (hRem60 : rem64.toNat < 2 ^ 60) :
    (rest : List AffStoreSpec) → (restSc : List AffStream) →
    ZeroPeel.PairForall (AffStreamMatchesSpec vsOuter) restSc rest →
    (ivs : List (Nat × Nat)) → (done : List (AffStream × BitVec 64 × Nat)) →
    (vsLocal : List ((t : Ty) × Val t)) →
    rem64Lvl < vsLocal.length → init64Lvl < vsLocal.length →
    lookupV (vsLocal ++ vsOuter) i64 (vsLocal.length - 1 - rem64Lvl) = some rem64 →
    lookupV (vsLocal ++ vsOuter) i64 (vsLocal.length - 1 - init64Lvl) = some init64 →
    ZeroPeel.PairForall (AffIntervalEntry vsLocal vsOuter init64 rem64) ivs done →
    (cont : Nat → TFlat rs) →
    ((extra : List ((t : Ty) × Val t)) →
      (done.reverse.map Prod.fst ++ restSc).Pairwise
        (fun a b => ByteDisj (a.ptr init64) (4 * rem64.toNat)
          (b.ptr init64) (4 * rem64.toNat)) →
      wp Γ Q X (denote Val Cont (cont (extra ++ vsLocal).length)
        (extra ++ vsLocal ++ vsOuter) lsAll) hm) →
    wp Γ Q X (denote Val Cont
      (mkAffStreamBounds is32 initArg rem64Lvl init64Lvl rest vsLocal.length ivs cont)
      (vsLocal ++ vsOuter) lsAll) hm
  | [], [], .nil, ivs, done, vsLocal, _, _, _, _, hDone, cont, hCont => by
    dsimp only [mkAffStreamBounds]
    have memEx : ∀ x ∈ ivs, ∃ e, AffIntervalEntry vsLocal vsOuter init64 rem64 x e := by
      clear hCont
      induction hDone with
      | nil => intro _ hx; cases hx
      | cons ha _ ih =>
        intro x hx; cases hx with | head => exact ⟨_, ha⟩ | tail _ ht => exact ih x ht
    refine mkAffPairChecks_wp hL1 hdInit hm hJInit (allIdxPairs ivs) vsLocal ?_ cont ?_
    · intro p hp
      obtain ⟨h1, h2⟩ := affAllIdxPairs_mem hp
      obtain ⟨e1, he1⟩ := memEx p.1 h1
      obtain ⟨e2, he2⟩ := memEx p.2 h2
      exact ⟨⟨_, he1.1⟩, ⟨_, he2.1⟩⟩
    · intro extra hPairDisj
      have hDoneEx : ZeroPeel.PairForall
          (AffIntervalEntry (extra ++ vsLocal) vsOuter init64 rem64) ivs done := by
        clear hCont hPairDisj
        induction extra with
        | nil => exact hDone
        | cons x _ ih => rw [List.cons_append]; exact affPairForall_entry_push x.2 ih
      have hDonePair : done.Pairwise (fun a b => ByteDisj a.2.1 a.2.2 b.2.1 b.2.2) :=
        affPairwise_of_allIdxPairs hDoneEx (fun p hp bx by_ hx hy => hPairDisj p hp _ _ hx.1 hy.1)
      have hRevPair : done.reverse.Pairwise (fun a b => ByteDisj a.2.1 a.2.2 b.2.1 b.2.2) :=
        affPairwise_reverse (fun _ _ h => byteDisj_symm h) done.reverse (by simpa using hDonePair)
      have hEntrySpec : ∀ e ∈ done.reverse, e.2.1 = e.1.ptr init64 ∧ e.2.2 = 4 * rem64.toNat :=
        fun e he =>
          let h := affIntervalEntry_done_spec hDone e (List.mem_reverse.mp he)
          ⟨h.1, h.2.1⟩
      have hAllDisj : (done.reverse.map Prod.fst ++ []).Pairwise
          (fun (a b : AffStream) => ByteDisj (a.ptr init64) (4 * rem64.toNat)
            (b.ptr init64) (4 * rem64.toNat)) := by
        rw [List.append_nil]
        refine affPairwise_map_spec (f := Prod.fst)
          (S := fun e => e.2.1 = e.1.ptr init64 ∧ e.2.2 = 4 * rem64.toNat)
          (R := fun a b => ByteDisj a.2.1 a.2.2 b.2.1 b.2.2) ?_ done.reverse hEntrySpec hRevPair
        intro a b ha hb hR
        rw [ha.1, ha.2, hb.1, hb.2] at hR; exact hR
      exact hCont extra hAllDisj
  | st :: rest, sc :: restSc, .cons hM hRest, ivs, done, vsLocal,
      hRemLt, hInitLt, hRemV, hInitV, hDone, cont, hCont => by
    have withIdx : ∀ (extraPre : List ((t : Ty) × Val t)) (idxVar : Arg K i64) (idxA : Arg Val i64),
        rem64Lvl < (extraPre ++ vsLocal).length → init64Lvl < (extraPre ++ vsLocal).length →
        denoteArg ((extraPre ++ vsLocal) ++ vsOuter) idxVar = some idxA →
        idxA.val = init64 + sc.oVal →
        lookupV ((extraPre ++ vsLocal) ++ vsOuter) i64
          ((extraPre ++ vsLocal).length - 1 - rem64Lvl) = some rem64 →
        lookupV ((extraPre ++ vsLocal) ++ vsOuter) i64
          ((extraPre ++ vsLocal).length - 1 - init64Lvl) = some init64 →
        ZeroPeel.PairForall (AffIntervalEntry (extraPre ++ vsLocal) vsOuter init64 rem64) ivs done →
        wp Γ Q X (denote Val Cont
          (.let_ (op2 (.shl i64) idxVar (.imm 2#64))
            (.let_ (op2 (.add i64) (tArgShift ((extraPre ++ vsLocal).length + 1) st.base) (.var 0))
              (.let_ (op2 (.shl i64)
                  (.var ((extraPre ++ vsLocal).length + 2 - 1 - rem64Lvl)) (.imm 2#64))
                (.let_ (op2 (.add i64)
                    (.var ((extraPre ++ vsLocal).length + 3 - 1 -
                      ((extraPre ++ vsLocal).length + 1))) (.var 0))
                  (.let_ (op2 (.cmp .ule i64 .bool rfl)
                      (.var ((extraPre ++ vsLocal).length + 4 - 1 -
                        ((extraPre ++ vsLocal).length + 1))) (.var 0))
                    (.jnz (.var 0)
                      (mkAffStreamBounds is32 initArg rem64Lvl init64Lvl rest
                        ((extraPre ++ vsLocal).length + 5)
                        (((extraPre ++ vsLocal).length + 1,
                          (extraPre ++ vsLocal).length + 3) :: ivs) cont)
                      (.jump (ts := [affIvTy is32]) 1
                        (tArgShift ((extraPre ++ vsLocal).length + 5) initArg, ()))))))))
          ((extraPre ++ vsLocal) ++ vsOuter) lsAll) hm := by
      intro extraPre idxVar idxA hRem1Lt hInit1Lt hdIdx hIdxVal hRem1 hInit1 hDone1
      let vsL1 := extraPre ++ vsLocal
      dsimp only [op2]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq, hdIdx]
      have hImm2 : denoteArg (vsL1 ++ vsOuter) (.imm 2#64 : Arg K i64) = some (.imm 2#64) := rfl
      rw [hImm2, wp_let]; dsimp only [Op.wp]
      refine liftOp_shl64_args_wp (a := idxA) (s := 2#64) ?_
      dsimp only [pushTup]
      let shVal : BitVec 64 := (init64 + sc.oVal) <<< 2
      have hShEq : idxA.val <<< ((2#64 : BitVec 64).toNat % 64) = shVal := by
        rw [hIdxVal]; rfl
      rw [hShEq]
      let vsL2 := ⟨i64, shVal⟩ :: vsL1
      have hLen2 : vsL2.length = vsL1.length + 1 := rfl
      rw [← List.cons_append, ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
      have hdBaseSh : denoteArg (vsL2 ++ vsOuter) (tArgShift (vsL1.length + 1) st.base) =
          some sc.baseA := by
        rw [← hLen2]
        simpa [tArgShift] using (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vsL2 vsOuter
          st.base).trans hM.1
      have hV0_2 : denoteArg (vsL2 ++ vsOuter) (.var 0 : Arg K i64) = some (.var shVal) :=
        denoteArg_var0 _ _
      rw [hdBaseSh, hV0_2, wp_let]; dsimp only [Op.wp]
      refine liftOp_add_args_wp (Or.inr rfl) (a := sc.baseA) (b := (.var shVal : Arg Val i64)) ?_
      dsimp only [pushTup]
      let lo : BitVec 64 := sc.ptr init64
      have hLoEq : sc.baseA.val + (Arg.var shVal : Arg Val i64).val = lo := rfl
      rw [hLoEq]
      let vsL3 := ⟨i64, lo⟩ :: vsL2
      have hLen3 : vsL3.length = vsL1.length + 2 := by simp [vsL3, vsL2]
      have hRem3 := lookupV_lvl_push2 (u1 := i64) (y1 := lo) (u2 := i64) (y2 := shVal) hRem1Lt hRem1
      have hInit3 := lookupV_lvl_push2 (u1 := i64) (y1 := lo) (u2 := i64)
        (y2 := shVal) hInit1Lt hInit1
      have hLo3 : lookupV (vsL3 ++ vsOuter) i64 (vsL3.length - 1 - (vsL1.length + 1)) =
          some lo := by
        dsimp only [vsL3]
        rw [hLen3, show vsL1.length + 2 - 1 - (vsL1.length + 1) = 0 by omega]; rfl
      rw [← List.cons_append, ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
      have hVRem3 : denoteArg (vsL3 ++ vsOuter)
          (.var (vsL1.length + 2 - 1 - rem64Lvl) : Arg K i64) =
          some (.var rem64) := by
        dsimp only [denoteArg]; rw [← hLen3, hRem3]
      have hImm2_3 : denoteArg (vsL3 ++ vsOuter) (.imm 2#64 : Arg K i64) = some (.imm 2#64) := rfl
      rw [hVRem3, hImm2_3, wp_let]; dsimp only [Op.wp]
      refine liftOp_shl64_args_wp (a := .var rem64) (s := 2#64) ?_
      dsimp only [pushTup]
      have hTotEq : (Arg.var rem64 : Arg Val i64).val <<< ((2#64 : BitVec 64).toNat % 64) =
          BitVec.ofNat 64 (4 * rem64.toNat) := by
        dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq
        have h4Lt : 4 * rem64.toNat < 2 ^ 64 := by
          have : (2 ^ 62 : Nat) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
          have : (2 ^ 60 : Nat) < 2 ^ 62 := Nat.pow_lt_pow_right (by decide) (by decide)
          omega
        rw [BitVec.toNat_shiftLeft, show (2#64 : BitVec 64).toNat % 64 = 2 by decide,
          Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4Lt]; omega
      rw [hTotEq]
      let totVal : BitVec 64 := BitVec.ofNat 64 (4 * rem64.toNat)
      let vsL4 := ⟨i64, totVal⟩ :: vsL3
      have hLen4 : vsL4.length = vsL1.length + 3 := by simp [vsL4, hLen3]
      have hLo4 := lookupV_lvl_push (u := i64) (y := totVal) (by rw [hLen3]; omega) hLo3
      rw [← List.cons_append, ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
      have hVLo4 : denoteArg (vsL4 ++ vsOuter)
          (.var (vsL1.length + 3 - 1 - (vsL1.length + 1)) : Arg K i64) =
          some (.var lo) := by dsimp only [denoteArg]; rw [← hLen4, hLo4]
      have hV0_4 : denoteArg (vsL4 ++ vsOuter) (.var 0 : Arg K i64) = some (.var totVal) :=
        denoteArg_var0 _ _
      rw [hVLo4, hV0_4, wp_let]; dsimp only [Op.wp]
      refine liftOp_add_args_wp (Or.inr rfl) (a := .var lo) (b := .var totVal) ?_
      rw [show (Arg.var lo : Arg Val i64).val = lo from rfl,
        show (Arg.var totVal : Arg Val i64).val = totVal from rfl]
      let hi : BitVec 64 := lo + totVal
      let vsL5 := ⟨i64, hi⟩ :: vsL4
      have hLen5 : vsL5.length = vsL1.length + 4 := by simp [vsL5, hLen4]
      have hLo5 := lookupV_lvl_push (u := i64) (y := hi) (by rw [hLen4]; omega) hLo4
      dsimp only [pushTup]; rw [← List.cons_append]
      rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
      have hVLo5 : denoteArg (vsL5 ++ vsOuter)
          (.var (vsL1.length + 4 - 1 - (vsL1.length + 1)) : Arg K i64) =
          some (.var lo) := by dsimp only [denoteArg]; rw [← hLen5, hLo5]
      have hV0_5 : denoteArg (vsL5 ++ vsOuter) (.var 0 : Arg K i64) = some (.var hi) :=
        denoteArg_var0 _ _
      rw [hVLo5, hV0_5, wp_let]; dsimp only [Op.wp]
      refine liftOp_cmp_args_wp (Or.inr rfl) (o := .ule) (a := .var lo) (b := .var hi) ?_
      rw [show (Arg.var lo : Arg Val i64).val = lo from rfl,
        show (Arg.var hi : Arg Val i64).val = hi from rfl]
      let cNoWrap := CmpOp.ule.evalBits lo hi
      let pre5 : List ((t : Ty) × Val t) :=
        [⟨Ty.bool, cNoWrap⟩, ⟨i64, hi⟩, ⟨i64, totVal⟩, ⟨i64, lo⟩, ⟨i64, shVal⟩]
      let vsL6 := pre5 ++ vsL1
      have hLen6 : vsL6.length = vsL1.length + 5 := by simp [vsL6, pre5]
      dsimp only [pushTup]; rw [ZeroPeel.denote_jnz_eq, denoteArg_var0]
      rw [show (⟨Ty.bool, cNoWrap⟩ :: (vsL5 ++ vsOuter)) = vsL6 ++ vsOuter from rfl]
      dsimp only; rw [wp_jnz, show (Arg.var cNoWrap : Arg Val Ty.bool).val = cNoWrap from rfl]
      constructor
      · intro hNoWrapTrue
        have hLeHi : lo.toNat ≤ hi.toNat := by
          dsimp only [cNoWrap, CmpOp.evalBits] at hNoWrapTrue
          exact of_decide_eq_true (by unfold BitVec.ule at hNoWrapTrue; exact hNoWrapTrue)
        have h4Lt : 4 * rem64.toNat < 2 ^ 63 := by
          have : (2 ^ 60 : Nat) < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by decide)
          have h4Pow : 4 * 2 ^ 60 = 2 ^ 62 := by
            rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
          have : (2 ^ 62 : Nat) < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by decide)
          omega
        have hTotNat : totVal.toNat = 4 * rem64.toNat := by
          dsimp only [totVal]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
            have : (2 ^ 63 : Nat) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide); omega)]
        have hNoWrapNat : lo.toNat + 4 * rem64.toNat < 2 ^ 64 := by
          have hSum := BitVec.toNat_add lo totVal
          change hi.toNat = (lo.toNat + totVal.toNat) % 2 ^ 64 at hSum
          rw [hTotNat] at hSum
          rcases Nat.lt_or_ge (lo.toNat + 4 * rem64.toNat) (2 ^ 64) with hLt | hGe
          · exact hLt
          · have hSub : (lo.toNat + 4 * rem64.toNat) % 2 ^ 64 =
                lo.toNat + 4 * rem64.toNat - 2 ^ 64 := by omega
            rw [hSub] at hSum; omega
        have hRem6 := lookupV_lvl_append pre5 hRem1Lt hRem1
        have hInit6 := lookupV_lvl_append pre5 hInit1Lt hInit1
        have hLo6 : lookupV (vsL6 ++ vsOuter) i64 (vsL6.length - 1 - (vsL1.length + 1)) =
            some lo := by
          dsimp only [vsL6, pre5, vsL1]
          rw [hLen6, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
            List.cons_append, show vsL1.length + 5 - 1 - (vsL1.length + 1) = 3 by omega]
          rfl
        have hHi6 : lookupV (vsL6 ++ vsOuter) i64 (vsL6.length - 1 - (vsL1.length + 3)) =
            some (lo + BitVec.ofNat 64 (4 * rem64.toNat)) := by
          dsimp only [vsL6, pre5]; rw [hLen6, List.cons_append, List.cons_append,
            show vsL1.length + 5 - 1 - (vsL1.length + 3) = 1 by omega]; rfl
        have hEntryNew : AffIntervalEntry vsL6 vsOuter init64 rem64
            (vsL1.length + 1, vsL1.length + 3) (sc, lo, 4 * rem64.toNat) :=
          ⟨⟨by rw [hLen6]; omega, by rw [hLen6]; omega, hNoWrapNat, hLo6, hHi6⟩, rfl, rfl⟩
        have hDone6 : ZeroPeel.PairForall
            (AffIntervalEntry vsL6 vsOuter init64 rem64) ivs done := by
          dsimp only [vsL6, vsL1]
          exact affPairForall_entry_append pre5 hDone1
        change wp Γ Q X (denote Val Cont
          (mkAffStreamBounds is32 initArg rem64Lvl init64Lvl rest (vsL1.length + 5)
            ((vsL1.length + 1, vsL1.length + 3) :: ivs) cont)
          (vsL6 ++ vsOuter) lsAll) hm
        rw [← hLen6]
        refine mkAffStreamBounds_wp hL1 hdInit hm hJInit hRem60 rest restSc hRest
          ((vsL1.length + 1, vsL1.length + 3) :: ivs) ((sc, lo, 4 * rem64.toNat) :: done)
          vsL6 (by rw [hLen6]; dsimp only [vsL1]; omega)
          (by rw [hLen6]; dsimp only [vsL1]; omega)
          (by simpa [vsL6, vsL1, List.append_assoc] using hRem6)
          (by simpa [vsL6, vsL1, List.append_assoc] using hInit6)
          (.cons hEntryNew hDone6) cont ?_
        intro extraRest hDisjAll
        let extraAll := extraRest ++ pre5 ++ extraPre
        have hAppAll : extraAll ++ vsLocal = extraRest ++ vsL6 := by
          simp [extraAll, vsL6, vsL1, List.append_assoc]
        have hC := hCont extraAll (by simpa [List.reverse_cons, List.append_assoc] using hDisjAll)
        simpa only [hAppAll, List.append_assoc] using hC
      · intro _
        have hInitSh : denoteArg (vsL6 ++ vsOuter) (tArgShift (vsL1.length + 5) initArg) =
            some initA := by
          rw [← hLen6]
          simpa [tArgShift] using (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vsL6 vsOuter
            initArg).trans hdInit
        rw [ZeroPeel.denote_jump_eq, ZeroPeel.denoteArgs_singleton_eq, hL1, hInitSh]
        dsimp only; rw [wp_jump]; exact hJInit
    dsimp only [mkAffStreamBounds]
    cases hOff : st.off? with
    | none =>
      have hO : sc.oVal = 0#64 := by
        have hm2 := hM.2.1; dsimp only [ZeroPeel.offVal] at hm2; rw [hOff] at hm2
        exact (Option.some.inj hm2).symm
      have hVInit : denoteArg (vsLocal ++ vsOuter)
          (.var (vsLocal.length - 1 - init64Lvl) : Arg K i64) = some (.var init64) := by
        dsimp only [denoteArg]; rw [hInitV]
      exact withIdx [] (.var (vsLocal.length - 1 - init64Lvl)) (.var init64)
        hRemLt hInitLt hVInit (by dsimp only [Arg.val]; rw [hO, BitVec.add_zero]) hRemV hInitV hDone
    | some off =>
      have hOffArg : ∃ aOff : Arg Val i64, denoteArg vsOuter off = some aOff ∧
          aOff.val = sc.oVal := by
        have hm2 := hM.2.1; dsimp only [ZeroPeel.offVal] at hm2; rw [hOff] at hm2
        exact Option.map_eq_some_iff.mp hm2
      obtain ⟨aOff, hdOffA, haOffVal⟩ := hOffArg
      dsimp only [op2]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
      have hVInit : denoteArg (vsLocal ++ vsOuter)
          (.var (vsLocal.length - 1 - init64Lvl) : Arg K i64) = some (.var init64) := by
        dsimp only [denoteArg]; rw [hInitV]
      have hOffSh : denoteArg (vsLocal ++ vsOuter) (tArgShift vsLocal.length off) = some aOff := by
        simpa [tArgShift] using
          (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vsLocal vsOuter off).trans hdOffA
      rw [hVInit, hOffSh, wp_let]; dsimp only [Op.wp]
      refine liftOp_add_args_wp (Or.inr rfl) (a := .var init64) (b := aOff) ?_
      dsimp only [pushTup]; rw [haOffVal]; dsimp only [Arg.val]
      let pre1 : List ((t : Ty) × Val t) := [⟨i64, init64 + sc.oVal⟩]
      let vsL1 := pre1 ++ vsLocal
      have hLen1 : vsL1.length = vsLocal.length + 1 := rfl
      have hRem1 : lookupV (vsL1 ++ vsOuter) i64 (vsL1.length - 1 - rem64Lvl) = some rem64 := by
        dsimp only [vsL1, pre1]; rw [List.cons_append]
        exact lookupV_lvl_push (u := i64) (y := init64 + sc.oVal) hRemLt hRemV
      have hInit1 : lookupV (vsL1 ++ vsOuter) i64 (vsL1.length - 1 - init64Lvl) = some init64 := by
        dsimp only [vsL1, pre1]; rw [List.cons_append]
        exact lookupV_lvl_push (u := i64) (y := init64 + sc.oVal) hInitLt hInitV
      rw [← List.cons_append]
      change wp Γ Q X (denote Val Cont _ (vsL1 ++ vsOuter) lsAll) hm
      rw [← hLen1]
      exact withIdx pre1 (.var 0) (.var _) (by rw [hLen1]; omega) (by rw [hLen1]; omega)
        (denoteArg_var0 _ _) rfl hRem1 hInit1 (affPairForall_entry_push _ hDone)

end ZeroPeelAffine

end LeanQbe.T
