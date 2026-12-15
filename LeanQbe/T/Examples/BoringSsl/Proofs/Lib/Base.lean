/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.WPGenLemmas
public import LeanQbe.T.Native.RoPortable
public import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe
public import LeanQbe.T.Examples.Crypto.HmacHkdf.BoringHkdfProofs
public import LeanQbe.T.Examples.Crypto.Sha384.BoringCtxProofs
public import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProofs
public import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslCtProofs
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProofs
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslCtProofs
public import LeanQbe.T.Examples.Crypto.X25519.BoringSslProofs
public import LeanQbe.T.Examples.Crypto.Sha512.CtxProofs
public import LeanQbe.T.Examples.Crypto.Sha512.CtxProofsCt
public import LeanQbe.T.Examples.Crypto.Ed25519.Proofs
public import LeanQbe.T.Examples.Crypto.Ed25519.ProofsCT
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProofs
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslCtProofs
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Full
import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.All
import LeanQbe.T.InlineLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared BoringSSL Proof Infrastructure, 7-Module CryptoBase + CT, & FrameCalc Predicates (`Base`)

FrameCalc V2.9 foundation (`<= std3`, `0` ISA imports, `fperm` / `framecalc` only).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.SemExt LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.FiatCrypto
open LeanQbe.T.Examples.BoringSsl.Spec LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Full
open scoped LeanQbe.T.FC


export LeanQbe.T (loadVal_roLoadMem_of_mem loadVal_roLoadMem_of_ro)

/-! ## 1. Pure BitVec / Byte Lemmas & `fc_simp_set! bssl_bv` -/

public theorem bv8_zext32_eq_zero :
    ∀ d : BitVec 8, (BitVec.setWidth 32 d == 0#32) = (d == 0#8) := by decide
public theorem bv8_zext32_ne_zero (d : BitVec 8) : (BitVec.setWidth 32 d ≠ 0#32) ↔ d ≠ 0#8 :=
  ⟨fun h hd => h (by subst hd; rfl), fun h h0 =>
    h (beq_iff_eq.mp (bv8_zext32_eq_zero d ▸ beq_iff_eq.mpr h0))⟩
public theorem bv_zext_toNat {m n : Nat} (h : m ≤ n) (d : BitVec m) :
    (BitVec.setWidth n d).toNat = d.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le d.isLt (Nat.pow_le_pow_right (by decide) h))]
public theorem bv64_ofInt_eq_ofNat {n : Nat} (hlt : n < 2 ^ 64) :
    BitVec.ofInt 64 n = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hlt]
public theorem bv64_signExtend_zero : BitVec.signExtend 64 0#32 = 0#64 := by decide
public theorem bv64_signExtend_one : BitVec.signExtend 64 1#32 = 1#64 := by decide
public theorem bv64_signExtend_eight : BitVec.signExtend 64 8#32 = 8#64 := by decide

private theorem testBit63_of_div1 {k : Nat} (h : k / 2 ^ 63 = 1) : k.testBit 63 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, h]

public theorem bv64_ct_nz_indicator (x : BitVec 64) :
    ((x ||| (0#64 - x)) >>> 63) = if x = 0#64 then 0#64 else 1#64 := by
  by_cases hx : x = 0#64
  · subst hx; decide
  · simp only [hx, ↓reduceIte]
    have hpos : 0 < x.toNat := by have : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq h); omega
    have hlt := x.isLt; have horLt := (x ||| (0#64 - x)).isLt
    have hneg : (0#64 - x).toNat = 2 ^ 64 - x.toNat := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have hmsb : (x ||| (0#64 - x)).toNat.testBit 63 = true := by
      rw [BitVec.toNat_or, Nat.testBit_or]
      by_cases hhi : 2 ^ 63 ≤ x.toNat
      · rw [testBit63_of_div1 (by omega)]; rfl
      · rw [show (0#64 - x).toNat.testBit 63 = true from hneg ▸ testBit63_of_div1 (by omega)]; simp
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hmsb
    change (x ||| (0#64 - x)).toNat / 2 ^ 63 = 1; omega

public theorem toBytes_1_bv8 (v : BitVec 8) : Int.toBytes 1 v.toInt = [UInt8.ofNat v.toNat] := by
  have hv : (UInt8.ofNat v.toNat).toBitVec = v := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_eq_of_lt v.isLt]
  have h := FC.toBytes_ofInt_ofBytes_eq 1 [UInt8.ofNat v.toNat] rfl
  rwa [show (8 * 1 : Nat) = 8 from rfl, FC.ofInt_ofBytes_singleton, hv] at h

public theorem byte_At_eq_cell_i8 (p : BitVec 64) (b : UInt8) :
    Eq ([b].At p) = cell (t := i8) p b.toBitVec := by
  have hb : b.toBitVec = BitVec.ofInt 8 (Int.ofBytes [b]) := by
    apply BitVec.eq_of_toNat_eq; have hlt := b.toBitVec.isLt
    rw [show Int.ofBytes [b] = (b.toNat : Int) by simp [Int.ofBytes], BitVec.toNat_ofInt]
    dsimp only [UInt8.toNat] at hlt ⊢; omega
  rw [hb, FC.cell_i8_eq_bytes, FC.toBytes_ofInt_ofBytes 8 1 rfl (by simp)]; rfl

fc_simp_set! bssl_bv := [
  bv8_zext32_eq_zero, bv64_signExtend_zero, bv64_signExtend_one, bv64_signExtend_eight,
  bv64_ct_nz_indicator, toBytes_1_bv8, BitVec.add_zero, BitVec.zero_add, BitVec.sub_zero,
  Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
  beq_self_eq_true, bne_self_eq_false, ↓reduceIte
]

/-! ## 2. Generic Lifters & `len`-Parameterized Slice / Byte Helpers -/

public theorem roState_empty_extends (ro : RoState) : RoState.empty.Extends ro :=
  { addr_mono := fun _ _ h => nomatch h
    mem_mono := fun _ _ h => by
      simp only [RoState.empty, Std.ExtHashMap.getElem?_empty] at h; exact nomatch h }

public theorem wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {as rs : List Ty}
    {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRo_to_wpRoInd (f Val Cont xs) m
    (Func.wpRo_mono_ro (roState_empty_extends ro) (fun _ _ _ _ _ _ _ hG => hG)
      ((Func.wp_iff_wpRo_empty Γ f xs m Q X).mp h))

mutual
public theorem wpGen_env_agree_of_callsOk {W : Type} {S : ObsSem W} (hS : S.Mono)
    {Γ Γ' : WpEnvG W} {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {Q : PostG W rs} {X : XPostG W} {G : Ctx Val (fun _ => Unit)}
    {D : Ctx (ContG W) (fun _ => Unit)} {e₁ : Expr Val (ContG W) rs}
    {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs} (hwf : Wf G D e₁ e₂)
    (hcalls : e₂.callsOk allowed exits)
    (hΓ : ∀ f as bs, (f, as, bs) ∈ allowed →
      ∀ xs m w P E, Γ.call f as bs xs m w P E → Γ'.call f as bs xs m w P E) :
    ∀ m w, wpGen S Γ Q X e₁ m w → wpGen S Γ' Q X e₁ m w := by
  cases hwf with
  | let_ _ hk => intro m w h; simp only [wpGen, Op.wp] at h ⊢
                 exact OpCode.wp_mono _ _ (fun r => hS.let_mono _ _ w _ _
                   (wpGen_env_agree_of_callsOk hS (hk r (Tup.units _)) hcalls hΓ m)) h
  | roAddr _ _ | fnAddr _ _ | callInd _ _ _ | jump _ _ | ret _ | exit _ _ | hlt =>
      exact fun _ _ h => h
  | load _ _ hk => exact fun m w ⟨v, hv, h⟩ =>
      ⟨v, hv, hS.load_mono _ _ w _ _ (wpGen_env_agree_of_callsOk hS (hk v ()) hcalls hΓ m) h⟩
  | store _ _ hk => exact fun m w ⟨hok, h⟩ =>
      ⟨hok, hS.store_mono _ _ w _ _ (wpGen_env_agree_of_callsOk hS hk hcalls hΓ _) h⟩
  | call f _ hk =>
      exact fun m w h => hS.call_mono f w _ _ (fun w' ⟨P, E, hG, hP, hE⟩ =>
        ⟨P, E, hΓ f _ _ hcalls.1 _ m w' P E hG, fun r m' w'' hr =>
          wpGen_env_agree_of_callsOk hS (hk r (Tup.units _)) hcalls.2 hΓ m' w'' (hP r m' w'' hr),
          hE⟩) h
  | callTable tbl _ _ hk =>
      exact fun m w ⟨f, hg, h⟩ => ⟨f, hg, hS.callTable_mono tbl _ f w _ _
        (fun w' ⟨P, E, hG, hP, hE⟩ =>
          ⟨P, E, hΓ f _ _ (hcalls.1 f (List.mem_of_getElem? hg)) _ m w' P E hG, fun r m' w'' hr =>
            wpGen_env_agree_of_callsOk hS (hk r (Tup.units _)) hcalls.2 hΓ m' w'' (hP r m' w'' hr),
            hE⟩) h⟩
  | @stackalloc _ _ sz al _ _ _ _ _ hb hk =>
      exact fun m w ⟨hok, h⟩ => ⟨hok, fun p bs hal hl ma hm => hS.stackalloc_mono sz al p w
        _ _ (fun w' h1 done hd => wpGen_env_agree_of_callsOk hS (hb p () done ()) hcalls.1 hΓ
          ma w' (h1 done fun r mo w'' ⟨m', hm', hr⟩ => hd r mo w''
            ⟨m', hm', wpGen_env_agree_of_callsOk hS (hk r (Tup.units _)) hcalls.2 hΓ m' w'' hr⟩))
        (h p bs hal hl ma hm)⟩
  | jnz _ ht he =>
      exact fun m w h => hS.jnz_mono _ w _ _ (fun w' ⟨h1, h0⟩ =>
        ⟨fun hc => wpGen_env_agree_of_callsOk hS ht hcalls.1 hΓ m w' (h1 hc),
         fun hc => wpGen_env_agree_of_callsOk hS he hcalls.2 hΓ m w' (h0 hc)⟩) h
  | group hb hk =>
      exact fun m w h Js hc => wpGen_env_agree_of_callsOk hS (hk Js (Tup.units _))
        hcalls.2 hΓ m w (h Js (closedG_agree hS (hb Js (Tup.units _)) hcalls.1 hΓ hc))

private theorem closedG_agree {W : Type} {S : ObsSem W} (hS : S.Mono)
    {Γ Γ' : WpEnvG W} {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {Q : PostG W rs} {X : XPostG W} {G : Ctx Val (fun _ => Unit)}
    {D : Ctx (ContG W) (fun _ => Unit)} {sig : List (List Ty)}
    {bs₁ : Blocks Val (ContG W) rs sig} {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig}
    (hwfb : WfB G D bs₁ bs₂) (hcalls : bs₂.callsOk allowed exits)
    (hΓ : ∀ f as bs, (f, as, bs) ∈ allowed →
      ∀ xs m w P E, Γ.call f as bs xs m w P E → Γ'.call f as bs xs m w P E)
    {Js : Tup (ContG W) sig} (hc : ClosedG S Γ' Q X bs₁ Js) : ClosedG S Γ Q X bs₁ Js := by
  cases hwfb with
  | nil => trivial
  | cons hbh hbs => exact ⟨fun xs m w hw =>
      hc.1 xs m w (wpGen_env_agree_of_callsOk hS (hbh xs (Tup.units _)) hcalls.1 hΓ m w hw),
      closedG_agree hS hbs hcalls.2 hΓ hc.2⟩
end

private theorem liftCl_to_ro {W : Type} {S : ObsSem W} (ro : RoState) (Γ : WpEnvG W)
    (Ψ : CodeSpecEnvG W) {rs : List Ty} {Q : PostG W rs} {X : XPostG W} :
    {sig : List (List Ty)} → (bs : Blocks Val (ContG W) rs sig) → (Js : Tup (ContG W) sig) →
    (∀ ts (i : Member ts sig) xs m w,
      wpGen S Γ Q X (bs.get i xs) m w → wpGenRo ro S Γ Ψ Q X (bs.get i xs) m w) →
    ClosedGenRo ro S Γ Ψ Q X bs Js → ClosedG S Γ Q X bs Js
  | [], .nil, (), _, _ => trivial
  | _ :: _, .cons _ bs, (_, js), hs, hcr =>
    ⟨fun xs m w hb => hcr.1 xs m w (hs _ .here xs m w hb),
      liftCl_to_ro ro Γ Ψ bs js (fun ts i => hs ts (.there i)) hcr.2⟩

private theorem wpGen_to_wpGenRo_aux {W : Type} {S : ObsSem W} (hS : S.Mono)
    (hhlt : ∀ w, ¬ S.onHlt w) (ro : RoState) (Γ : WpEnvG W) (Ψ : CodeSpecEnvG W) {rs : List Ty}
    (e : Expr Val (ContG W) rs) :
    ∀ {Q : PostG W rs} {X : XPostG W} (m : Mem 64) (w : W),
      wpGen S Γ Q X e m w → wpGenRo ro S Γ Ψ Q X e m w := by
  induction e using Expr.induct with
  | let_ op _ ih => intro Q X m w h; dsimp only [wpGen, wpGenRo, Op.wp] at h ⊢
                    exact OpCode.wp_mono op.code _ (fun r => hS.let_mono op.code _ w _ _ (ih r m)) h
  | roAddr _ _ _ | fnAddr _ _ _ | callInd _ _ _ _ => exact fun _ w h => absurd h (hhlt w)
  | load t _ _ ih => exact fun m w ⟨v, hv, h⟩ =>
      ⟨v, loadVal_roLoadMem_of_mem hv, hS.load_mono t _ w _ _ (ih v m) h⟩
  | store _ _ _ ih => exact fun _ w ⟨hok, h⟩ => ⟨hok, hS.store_mono _ _ w _ _ (ih _) h⟩
  | call f _ _ ih => exact fun _ w h => hS.call_mono f w _ _ (fun _ ⟨P, E, hG, hP, hE⟩ =>
      ⟨P, E, hG, fun r m' w'' hr => ih r m' w'' (hP r m' w'' hr), hE⟩) h
  | callTable tbl idx _ _ ih =>
      exact fun _ w ⟨f, hf, h⟩ => ⟨f, hf, hS.callTable_mono tbl idx.val f w _ _
        (fun _ ⟨P, E, hG, hP, hE⟩ =>
          ⟨P, E, hG, fun r m' w'' hr => ih r m' w'' (hP r m' w'' hr), hE⟩) h⟩
  | stackalloc sz al _ _ ihb ihk =>
      exact fun _ w ⟨hok, h⟩ => ⟨hok, fun p bs hal hl _ ma hm =>
        hS.stackalloc_mono sz al p w _ _ (fun w' hb done hd => ihb p done ma w'
          (hb done fun r mo w'' ⟨m', hm', hk⟩ => hd r mo w'' ⟨m', hm', ihk r m' w'' hk⟩))
          (h p bs hal hl ma hm)⟩
  | jnz _ _ _ iht ihe =>
      exact fun m w h => hS.jnz_mono _ w _ _
        (fun w' ⟨ht, he⟩ => ⟨fun hc => iht m w' (ht hc), fun hc => ihe m w' (he hc)⟩) h
  | jump _ _ | ret _ | exit _ _ | hlt => exact fun _ _ h => h
  | group bodies _ ihb ihk =>
      exact fun m w h Js hc => ihk Js m w (h Js (liftCl_to_ro ro Γ Ψ (bodies Js) Js
        (fun _ i xs m' w' hb => ihb Js i xs m' w' hb) hc))

public theorem wpGen_to_wpGenRo {W : Type} {S : ObsSem W} (hS : S.Mono) (hhlt : ∀ w, ¬ S.onHlt w)
    (ro : RoState) (Γ : WpEnvG W) (Ψ : CodeSpecEnvG W) {as rs : List Ty} {f : Func as rs}
    {xs : Tup Val as} {m : Mem 64} {w : W} {Q : PostG W rs} {X : XPostG W}
    (h : Func.wpGen S Γ f xs m w Q X) : Func.wpGenRo ro S Γ Ψ f xs m w Q X :=
  wpGen_to_wpGenRo_aux hS hhlt ro Γ Ψ (f Val (ContG W) xs) m w h

public theorem wpGenCt_to_wpGenRo (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) {as rs : List Ty} {f : Func as rs} {xs : Tup Val as}
    {m : Mem 64} {w : LeakTrace} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (h : Func.wpGen ObsSem.ct Γ f xs m w Q X) : Func.wpGenRo ro ObsSem.ct Γ Ψ f xs m w Q X :=
  wpGen_to_wpGenRo ObsSem.ct_mono (fun _ h => h) ro Γ Ψ h

public theorem wpRoInd_loop1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} (body : Cont ts → Tup Val ts → Expr Val Cont rs)
    (entry : Cont ts → Expr Val Cont rs) (Inv : Nat → Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) n xs m, (∀ n' ys m', n' < n → Inv n' ys m' → J ys m') →
      Inv n xs m → wpRoInd ro Γ Ψ Q X (body J xs) m)
    (hentry : ∀ J : Cont ts, (∀ n xs m, Inv n xs m → J xs m) →
      wpRoInd ro Γ Ψ Q X (entry J) m) : wpRoInd ro Γ Ψ Q X (loop1 body entry) m := by
  dsimp only [loop1, wpRoInd]; intro ⟨J, ⟨⟩⟩ hc; apply hentry; intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro xs m hI
      exact hc.1 xs m (hbody J n xs m (fun n' ys m' hlt => ih n' hlt ys m') hI)

public theorem wpGenRo_loop1 {W : Type} {S : ObsSem W} {ro : RoState} {Γ : WpEnvG W}
    {Ψ : CodeSpecEnvG W} {rs ts : List Ty} {Q : PostG W rs} {X : XPostG W}
    (body : ContG W ts → Tup Val ts → Expr Val (ContG W) rs)
    (entry : ContG W ts → Expr Val (ContG W) rs) (Inv_entry : Mem 64 → W → Prop)
    (Inv : Nat → Tup Val ts → Mem 64 → W → Prop)
    (hbody : ∀ (J : ContG W ts) n xs m w, (∀ n' ys m' w', n' < n → Inv n' ys m' w' → J ys m' w') →
      Inv n xs m w → wpGenRo ro S Γ Ψ Q X (body J xs) m w)
    (hentry : ∀ J : ContG W ts, (∀ n xs m w, Inv n xs m w → J xs m w) →
      ∀ m w, Inv_entry m w → wpGenRo ro S Γ Ψ Q X (entry J) m w)
    {m : Mem 64} {w : W} (h0 : Inv_entry m w) : wpGenRo ro S Γ Ψ Q X (loop1 body entry) m w := by
  dsimp only [loop1, wpGenRo]; intro ⟨J, ⟨⟩⟩ hc; refine hentry J (fun n => ?_) m w h0
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro xs m' w' hI
      exact hc.1 xs m' w' (hbody J n xs m' w' (fun n' ys m'' w'' hlt => ih n' hlt ys m'' w'') hI)

public theorem sep_slice_focus (p : BitVec 64) (bs : List UInt8) (len off n : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = len) (hfit : off + n ≤ len)
    (hmax : len < 2 ^ 64) (hm : (Eq (bs.At p) ⋆ R) m) :
    (Eq (((bs.drop off).take n).At (p + BitVec.ofNat 64 off)) ⋆
      (Eq ((bs.drop (off + n)).At (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆
        (Eq ((bs.take off).At p) ⋆ R))) m := by
  let pf := bs.take off; let md := (bs.drop off).take n; let tl := bs.drop (off + n)
  have hsp : bs = pf ++ (md ++ tl) := by
    have h2 : bs.drop off = md ++ tl := by
      simpa [md, tl, List.drop_drop, Nat.add_comm] using
        (List.take_append_drop n (bs.drop off)).symm
    simpa [pf, h2] using (List.take_append_drop off bs).symm
  have hml : md.length = n := List.length_take_of_le (by simp [hlen]; omega)
  have hpfl : pf.length = off := List.length_take_of_le (by omega)
  have htot : pf.length + (md ++ tl).length = len := by
    simpa [hlen, List.length_append] using (congrArg List.length hsp).symm
  have h1 : (Eq (pf.At p) ⋆ Eq ((md ++ tl).At (p + BitVec.ofNat 64 off)) ⋆ R) m := by
    have hs : (Eq ((pf ++ (md ++ tl)).At p) ⋆ R) m := by
      rwa [show (pf ++ (md ++ tl)).At p = bs.At p by rw [← hsp]]
    have ha := Mem.At_append_sep pf (md ++ tl) p (by omega); rw [hpfl] at ha; rw [ha] at hs
    fperm hs
  have ha := Mem.At_append_sep md tl (p + BitVec.ofNat 64 off)
    (by have : (md ++ tl).length = md.length + tl.length := List.length_append; omega)
  rw [hml] at ha
  have h2 : ((Eq (pf.At p) ⋆ (Eq (md.At (p + BitVec.ofNat 64 off)) ⋆
      Eq (tl.At (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n)))) ⋆ R) m := by rw [← ha]; fperm h1
  dsimp only [pf, md, tl] at h2 ⊢; fperm h2

private theorem loadVal_bits_mem_only (p : BitVec 64) (bs : List UInt8) (len off w : Nat)
    (v : BitVec w) (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = len)
    (hfit : off + (Ty.bits w).bytes ≤ len) (hmax : len < 2 ^ 64)
    (hslice : (bs.drop off).take (Ty.bits w).bytes = Int.toBytes (Ty.bits w).bytes v.toInt)
    (hm : (Eq (bs.At p) ⋆ R) m) : loadVal m (.bits w) (p + BitVec.ofInt 64 off) = some v := by
  rw [bv64_ofInt_eq_ofNat (by omega)]
  have hf := sep_slice_focus p bs len off (Ty.bits w).bytes R m hlen hfit hmax hm; rw [hslice] at hf
  rw [loadVal_toBytes_bits (by omega : (Ty.bits w).bytes ≤ 2 ^ 64) hf, BitVec.ofInt_toInt]

public theorem loadVal_bits_mem_off (ro : RoState) (p : BitVec 64) (bs : List UInt8)
    (len off w : Nat) (v : BitVec w) (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = len)
    (hfit : off + (Ty.bits w).bytes ≤ len) (hmax : len < 2 ^ 64)
    (hslice : (bs.drop off).take (Ty.bits w).bytes = Int.toBytes (Ty.bits w).bytes v.toInt)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) (.bits w) (p + BitVec.ofInt 64 off) = some v :=
  loadVal_roLoadMem_of_mem (loadVal_bits_mem_only p bs len off w v R m hlen hfit hmax hslice hm)

public theorem loadVal_bits_ro_off (ro : RoState) (p : BitVec 64) (bs : List UInt8)
    (len off w : Nat) (v : BitVec w) (R_ro : Mem 64 → Prop) (m : Mem 64)
    (hdisj : m.inter ro.mem = ∅) (hlen : bs.length = len) (hfit : off + (Ty.bits w).bytes ≤ len)
    (hmax : len < 2 ^ 64)
    (hslice : (bs.drop off).take (Ty.bits w).bytes = Int.toBytes (Ty.bits w).bytes v.toInt)
    (hro : (Eq (bs.At p) ⋆ R_ro) ro.mem) :
    loadVal (roLoadMem ro.mem m) (.bits w) (p + BitVec.ofInt 64 off) = some v :=
  loadVal_roLoadMem_of_ro hdisj
    (loadVal_bits_mem_only p bs len off w v R_ro ro.mem hlen hfit hmax hslice hro)

public theorem storeOk_bits_mem_off (p : BitVec 64) (bs : List UInt8) (len off w : Nat)
    (v0 : BitVec w) (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = len)
    (hfit : off + (Ty.bits w).bytes ≤ len) (hmax : len < 2 ^ 64)
    (hslice : (bs.drop off).take (Ty.bits w).bytes = Int.toBytes (Ty.bits w).bytes v0.toInt)
    (hm : (Eq (bs.At p) ⋆ R) m) : storeOk m (.bits w) (p + BitVec.ofInt 64 off) := by
  rw [bv64_ofInt_eq_ofNat (by omega)]
  have hf := sep_slice_focus p bs len off (Ty.bits w).bytes R m hlen hfit hmax hm; rw [hslice] at hf
  exact ⟨_, Mem.loadInt_sep (Int.toBytes (Ty.bits w).bytes v0.toInt)
    (p + BitVec.ofNat 64 off) (Ty.bits w).bytes _ m hf (Int.toBytes_length _ _) (by omega)⟩

private theorem byte_slice_eq (bs : List UInt8) (off : Nat) (h : off < bs.length) :
    (bs.drop off).take 1 = Int.toBytes 1 (bs[off]'h).toBitVec.toInt := by
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero, toBytes_1_bv8]; simp

public theorem load_byte_off_ro (ro : RoState) (p : BitVec 64) (bs : List UInt8) (len off : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = len) (hfit : off < len)
    (hmax : len < 2 ^ 64) (hm : (Eq (bs.At p) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 off) =
      some (bs[off]'(by omega)).toBitVec := by
  have h := loadVal_bits_mem_off ro p bs len off 8 (bs[off]'(by omega)).toBitVec R m hlen
    (by simp [Ty.bytes, Ty.size]; omega) hmax
    (by simpa [Ty.bytes, Ty.size] using byte_slice_eq bs off (by omega)) hm
  rwa [bv64_ofInt_eq_ofNat (by omega)] at h

public theorem load_byte_off_ro_mem (ro : RoState) (p : BitVec 64) (bs : List UInt8)
    (len off : Nat) (R_ro : Mem 64 → Prop) (m : Mem 64) (hdisj : m.inter ro.mem = ∅)
    (hlen : bs.length = len) (hfit : off < len) (hmax : len < 2 ^ 64)
    (hro : (Eq (bs.At p) ⋆ R_ro) ro.mem) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 off) =
      some (bs[off]'(by omega)).toBitVec := by
  have h := loadVal_bits_ro_off ro p bs len off 8 (bs[off]'(by omega)).toBitVec R_ro m hdisj hlen
    (by simp [Ty.bytes, Ty.size]; omega) hmax
    (by simpa [Ty.bytes, Ty.size] using byte_slice_eq bs off (by omega)) hro
  rwa [bv64_ofInt_eq_ofNat (by omega)] at h

public theorem store_byte_off (p : BitVec 64) (bs : List UInt8) (len off : Nat) (v : BitVec 8)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = len) (hfit : off < len)
    (hmax : len < 2 ^ 64) (hm : (Eq (bs.At p) ⋆ R) m) :
    storeOk m i8 (p + BitVec.ofNat 64 off) ∧
      (Eq ((bs.set off (UInt8.ofNat v.toNat)).At p) ⋆ R)
        (storeMem m i8 (p + BitVec.ofNat 64 off) v) := by
  have hf := sep_slice_focus p bs len off 1 R m hlen (by omega) hmax hm
  rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero,
    byte_At_eq_cell_i8] at hf
  obtain ⟨hst, hm'⟩ := store_cell (t := i8) v (by decide) hf; refine ⟨hst, ?_⟩
  have hbv : (UInt8.ofNat v.toNat).toBitVec = v := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_eq_of_lt v.isLt]
  rw [show cell (t := i8) (p + BitVec.ofNat 64 off) v =
    Eq ([UInt8.ofNat v.toNat].At (p + BitVec.ofNat 64 off)) from
    (by rw [hbv] : cell (t := i8) (p + BitVec.ofNat 64 off) v =
      cell (t := i8) (p + BitVec.ofNat 64 off) (UInt8.ofNat v.toNat).toBitVec).trans
      (byte_At_eq_cell_i8 _ _).symm] at hm'
  have hpfl : (bs.take off).length = off := List.length_take_of_le (by omega)
  have h2l : ([UInt8.ofNat v.toNat] : List UInt8).length + (bs.drop (off + 1)).length ≤ 2 ^ 64 := by
    simp only [List.length_singleton, List.length_drop]; omega
  have htot : (bs.take off).length + ([UInt8.ofNat v.toNat] ++ bs.drop (off + 1)).length ≤ 2 ^ 64 :=
    by simp only [List.length_append, List.length_singleton, List.length_drop, hpfl]; omega
  rw [List.set_eq_take_append_cons_drop, ite_eq_left (by omega),
    show bs.take off ++ UInt8.ofNat v.toNat :: bs.drop (off + 1) =
      bs.take off ++ ([UInt8.ofNat v.toNat] ++ bs.drop (off + 1)) from rfl,
    Mem.At_append_sep _ _ p htot, hpfl, Mem.At_append_sep _ _ (p + BitVec.ofNat 64 off) h2l,
    List.length_singleton]; fperm hm'

/-! ## 3. `.data.rel.ro` Lookup & Generic Method-Table Slot Loader -/

private theorem rodataMemAt_lookup {roAddr : RoEnv} {codeAddr : CodeAddrEnv} :
    ∀ {ds : List RodataDef} {m : Mem 64} {d : RodataDef},
      d ∈ ds → rodataMemAt roAddr codeAddr ds m →
      ∃ p bs R, roAddr d.name = some p ∧ d.evalBytesAt roAddr codeAddr = some bs ∧
        0 < d.align ∧ d.align ∣ p.toNat ∧ p.toNat + d.byteSize < 2 ^ 64 ∧ (Eq (bs.At p) ⋆ R) m
  | [], _, _, hd, _ => nomatch hd
  | d0 :: ds, m, d, hd, hmem => by
    simp only [rodataMemAt] at hmem; rcases hmem with ⟨p0, bs0, ha0, hev0, hal0, hdvd0, hf0, hs0⟩
    rcases List.mem_cons.mp hd with rfl | ht
    · exact ⟨p0, bs0, rodataMemAt roAddr codeAddr ds, ha0, hev0, hal0, hdvd0, hf0, hs0⟩
    · obtain ⟨m0, mds, hu0, hd0, hm0, hmds⟩ := sep_iff.mp hs0
      obtain ⟨p, bs, R1, ha, hev, hal, hdvd, hfit, hR1⟩ := rodataMemAt_lookup ht hmds
      have hj : (Eq m0 ⋆ (Eq (bs.At p) ⋆ R1)) m :=
        hm0 ▸ (sep_iff.mpr ⟨m0, mds, hu0, hd0, hm0, hR1⟩ : (Eq (bs0.At p0) ⋆ (Eq (bs.At p) ⋆ R1)) m)
      exact ⟨p, bs, R1 ⋆ Eq m0, ha, hev, hal, hdvd, hfit, by fperm hj⟩

public theorem roConformsAt_roAddr {M : Module} {ro : RoState} (hconf : RoConformsAt M ro)
    {d : RodataDef} (hd : d ∈ M.rodata) :
    ∃ p bs R, ro.addr d.name = some p ∧ d.evalBytesAt ro.addr ro.codeAddr = some bs ∧
      0 < d.align ∧ d.align ∣ p.toNat ∧ p.toNat + d.byteSize < 2 ^ 64 ∧
      (Eq (bs.At p) ⋆ R) ro.mem := by
  obtain ⟨_, R0, hmem⟩ := hconf; obtain ⟨m1, m2, hu, hd12, h1, hm2⟩ := sep_iff.mp hmem
  obtain ⟨p, bs, R1, ha, hev, hal, hdvd, hfit, hR1⟩ := rodataMemAt_lookup hd h1
  have hj : ((Eq (bs.At p) ⋆ R1) ⋆ R0) ro.mem := sep_iff.mpr ⟨m1, m2, hu, hd12, hR1, hm2⟩
  exact ⟨p, bs, R1 ⋆ R0, ha, hev, hal, hdvd, hfit, by fperm hj⟩

public theorem roConformsAt_roAddr_byName {M : Module} {ro : RoState} (hconf : RoConformsAt M ro)
    {nm : Sym} (hex : M.rodata.any (fun d => d.name == nm) = true) : ∃ p, ro.addr nm = some p := by
  obtain ⟨d, hd, heq⟩ := List.any_eq_true.mp hex
  obtain ⟨p, _, _, ha, _⟩ := roConformsAt_roAddr hconf hd; exact ⟨p, beq_iff_eq.mp heq ▸ ha⟩

public theorem roMethodField_load (ro : RoState) (tblPtr fnPtr : BitVec 64) (bs : List UInt8)
    (len off : Nat) (R_ro : Mem 64 → Prop) (m : Mem 64) (hdisj : m.inter ro.mem = ∅)
    (hlen : bs.length = len) (hfit : off + 8 ≤ len) (hmax : len < 2 ^ 64)
    (hslice : (bs.drop off).take 8 = Int.toBytes 8 fnPtr.toInt)
    (hro : (Eq (bs.At tblPtr) ⋆ R_ro) ro.mem) :
    loadVal (roLoadMem ro.mem m) i64 (tblPtr + BitVec.ofInt 64 off) = some fnPtr :=
  loadVal_bits_ro_off ro tblPtr bs len off 64 fnPtr R_ro m hdisj hlen hfit hmax hslice hro

/-! ## 4. Complete 7-Module `bsslCryptoBaseEnv`, Fixed `bsslCryptoBaseCtEnv`, & Wf -/

@[expose] public def bsslHmacNames : List Sym := HmacHkdf.bsslHmacHkdfFns.map Fn.name
@[expose] public def bsslSha384Names : List Sym := Sha384.boringSha384Fns.map Fn.name
@[expose] public def bsslAesNames : List Sym := AesGcm.aesGcmBsslFns.map Fn.name
@[expose] public def bsslChachaNames : List Sym := ChaChaPoly.chaChaPolyBsslFns.map Fn.name
@[expose] public def bsslX25519Names : List Sym := X25519.x25519BsslFns.map Fn.name
@[expose] public def bsslSha512ExtraNames : List Sym := bsslSha512ExtraFns.map Fn.name
@[expose] public def bsslEd25519ExtraNames : List Sym := bsslEd25519ExtraFns.map Fn.name

@[expose] public def bsslP256Names : List Sym := P256Ecc.p256BsslFns.map Fn.name

@[expose] public def bsslDispatch8 {α : Type _} (f : Sym) (e1 e2 e3 e4 e5 e6 e7 e8 : α) : α :=
  if f ∈ bsslHmacNames then e1 else if f ∈ bsslSha384Names then e2
  else if f ∈ bsslAesNames then e3 else if f ∈ bsslChachaNames then e4
  else if f ∈ bsslX25519Names then e5 else if f ∈ bsslSha512ExtraNames then e6
  else if f ∈ bsslEd25519ExtraNames then e7 else e8

@[expose] public def bsslCryptoBaseEnv : Env := fun f as bs =>
  bsslDispatch8 f (HmacHkdf.bsslHmacHkdfEnv f as bs) (Sha384.boringSha384Env f as bs)
    (AesGcm.aesGcmBsslEnv f as bs) (ChaChaPoly.chaChaPolyBsslEnv f as bs)
    (X25519.x25519BsslEnv f as bs) (Sha512.Ctx.sha512CtxEnv f as bs) (Ed25519.ed25519Env f as bs)
    (P256Ecc.p256BsslEnv f as bs)

@[expose] public noncomputable def bsslCryptoBaseCtEnv : WpEnvG LeakTrace where
  call f as bs xs m tr Q X :=
    bsslDispatch8 f (HmacHkdf.bsslHmacHkdfCtEnv.call f as bs xs m tr Q X)
      (Sha384.boringSha384CtEnv.call f as bs xs m tr Q X)
      (AesGcm.aesGcmBsslCtEnv.call f as bs xs m tr Q X)
      (ChaChaPoly.chaChaPolyBsslCtEnv.call f as bs xs m tr Q X)
      (X25519.x25519BsslCtEnv.call f as bs xs m tr Q X ∨
       Ed25519.ed25519CtEnv.call f as bs xs m tr Q X)
      (Sha512.Ctx.sha512CtxCtEnv.call f as bs xs m tr Q X)
      (Ed25519.ed25519CtEnv.call f as bs xs m tr Q X)
      (P256Ecc.p256BsslCtEnv.call f as bs xs m tr Q X)

private theorem nd7 : (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames ++
    bsslX25519Names ++ bsslSha512ExtraNames ++ bsslEd25519ExtraNames ++ bsslP256Names).Nodup :=
  listNodup_nodup (by t_kernel_rfl)
private theorem nd6 : (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames ++
    bsslX25519Names ++ bsslSha512ExtraNames ++ bsslEd25519ExtraNames).Nodup :=
  (List.nodup_append.mp nd7).1
private theorem nd5 : (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames ++
    bsslX25519Names ++ bsslSha512ExtraNames).Nodup := (List.nodup_append.mp nd6).1
private theorem nd4 : (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames ++
    bsslX25519Names).Nodup := (List.nodup_append.mp nd5).1
private theorem nd3 : (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++
    bsslChachaNames).Nodup := (List.nodup_append.mp nd4).1
private theorem nd2 : (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames).Nodup :=
  (List.nodup_append.mp nd3).1
private theorem nd1 : (bsslHmacNames ++ bsslSha384Names).Nodup := (List.nodup_append.mp nd2).1
private theorem nmR {α} {xs ys : List α} {a : α} (h : (xs ++ ys).Nodup) (ha : a ∈ ys) : a ∉ xs :=
  fun hx => (List.nodup_append.mp h).2.2 a hx a ha rfl
private theorem disp1 {α} {f} (h : f ∈ bsslHmacNames) (a b c d e g k p : α) :
    bsslDispatch8 f a b c d e g k p = a := ite_eq_left h
private theorem disp2 {α} {f} (h : f ∈ bsslSha384Names) (a b c d e g k p : α) :
    bsslDispatch8 f a b c d e g k p = b := by simp [bsslDispatch8, nmR nd1 h, h]
private theorem disp3 {α} {f} (h : f ∈ bsslAesNames) (a b c d e g k p : α) :
    bsslDispatch8 f a b c d e g k p = c := by
  have h1 := nmR nd2 h; simp only [List.mem_append, not_or] at h1
  simp [bsslDispatch8, h1.1, h1.2, h]
private theorem disp4 {α} {f} (h : f ∈ bsslChachaNames) (a b c d e g k p : α) :
    bsslDispatch8 f a b c d e g k p = d := by
  have h1 := nmR nd3 h; simp only [List.mem_append, not_or] at h1
  simp [bsslDispatch8, h1.1.1, h1.1.2, h1.2, h]
private theorem disp5 {α} {f} (h : f ∈ bsslX25519Names) (a b c d e g k p : α) :
    bsslDispatch8 f a b c d e g k p = e := by
  have h1 := nmR nd4 h; simp only [List.mem_append, not_or] at h1
  simp [bsslDispatch8, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2, h]
private theorem disp6 {α} {f} (h : f ∈ bsslSha512ExtraNames) (a b c d e g k p : α) :
    bsslDispatch8 f a b c d e g k p = g := by
  have h1 := nmR nd5 h; simp only [List.mem_append, not_or] at h1
  simp [bsslDispatch8, h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2, h]
private theorem disp7 {α} {f} (h : f ∈ bsslEd25519ExtraNames) (a b c d e g k p : α) :
    bsslDispatch8 f a b c d e g k p = k := by
  have h1 := nmR nd6 h; simp only [List.mem_append, not_or] at h1
  simp [bsslDispatch8, h1.1.1.1.1.1, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2, h]
private theorem disp8 {α} {f} (h : f ∈ bsslP256Names) (a b c d e g k p : α) :
    bsslDispatch8 f a b c d e g k p = p := by
  have h1 := nmR nd7 h; simp only [List.mem_append, not_or] at h1
  simp [bsslDispatch8, h1.1.1.1.1.1.1, h1.1.1.1.1.1.2, h1.1.1.1.1.2, h1.1.1.1.2,
    h1.1.1.2, h1.1.2, h1.2]

private theorem sha512Ext_cOk :
    Module.checkFnsCallsOk [] [] (Sha384.boringSha384Fns.map Fn.sig) bsslSha512ExtraFns = true := by
  t_kernel_rfl
private theorem ed25519Ext_cOk :
    Module.checkFnsCallsOk [] [] (X25519.x25519BsslFns.map Fn.sig) bsslEd25519ExtraFns = true := by
  t_kernel_rfl
private theorem sha512Ext_fcOk :
    Module.checkFnsCallsOk [] [] ((HmacHkdf.bsslHmacHkdfFns ++ Sha384.boringSha384Fns ++
      AesGcm.aesGcmBsslFns ++ ChaChaPoly.chaChaPolyBsslFns ++ X25519.x25519BsslFns).map Fn.sig)
      bsslSha512ExtraFns = true := by t_kernel_rfl
private theorem ed25519Ext_fcOk :
    Module.checkFnsCallsOk [] [] ((HmacHkdf.bsslHmacHkdfFns ++ Sha384.boringSha384Fns ++
      AesGcm.aesGcmBsslFns ++ ChaChaPoly.chaChaPolyBsslFns ++ X25519.x25519BsslFns ++
      bsslSha512ExtraFns).map Fn.sig) bsslEd25519ExtraFns = true := by t_kernel_rfl

private theorem split_app {α : Type _} :
    ∀ {xs ys pre : List α} {x : α} {post : List α}, xs ++ ys = pre ++ x :: post →
      (∃ post₁, xs = pre ++ x :: post₁) ∨ (∃ pre₂, ys = pre₂ ++ x :: post ∧ pre = xs ++ pre₂)
  | [], _, pre, _, _, h => Or.inr ⟨pre, by simpa using h, rfl⟩
  | _ :: xs, ys, [], x, post, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact Or.inl ⟨xs, by simp [h.1]⟩
  | _ :: xs, ys, _ :: pre, x, post, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases split_app h.2 with ⟨p1, h1⟩ | ⟨p2, h2, rfl⟩
    · exact Or.inl ⟨p1, by simp [h.1, h1]⟩
    · exact Or.inr ⟨p2, h2, by simp [h.1]⟩

private theorem submod_wf {M : Module} {Γ : Env} (hM : ModuleOk Γ M)
    (hExt : M.externs = []) (hEx : M.exits = []) {pfx pre post : List Fn} {fn : Fn}
    (hsp : M.fns = pre ++ fn :: post) (hro : fn.roOk bsslTls13FullMod.roNames) :
    fn.Wf ∧ fn.callsOk ((pfx ++ pre).map Fn.sig) [] ∧ fn.roOk bsslTls13FullMod.roNames := by
  have hok := hM.fnsOk pre fn post hsp; simp only [hExt, hEx, List.map_nil, List.append_nil] at hok
  exact ⟨hok.1, Fn.callsOk_mono
    (fun s hs => by rw [List.map_append]; exact List.mem_append_right _ hs) hok.2.1, hro⟩

private theorem sha512Extra_mem_ctx {fn : Fn} (h : fn ∈ bsslSha512ExtraFns) :
    fn ∈ Sha512.Ctx.sha512CtxMod.fns := by
  simp only [bsslSha512ExtraFns, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Sha512.Ctx.sha512CtxMod, Sha512.Ctx.sha512CtxFns]

public theorem bsslTls13FullMod_calls_ro_wf_ok :
    ∀ pre fn post, bsslTls13FullMod.fns = pre ++ fn :: post →
      fn.Wf ∧ fn.callsOk (pre.map Fn.sig) [] ∧ fn.roOk bsslTls13FullMod.roNames := by
  intro pre fn post hsplit
  have hro : fn.roOk bsslTls13FullMod.roNames := bsslTls13FullMod_roOk fn (hsplit ▸ by simp)
  rw [bsslTls13FullMod, bsslTls13FullFns] at hsplit
  rcases split_app hsplit with ⟨_, hBase⟩ | ⟨preC, hC, rfl⟩
  · rw [bsslCryptoBaseFns] at hBase
    rcases split_app hBase with ⟨_, h17⟩ | ⟨pre8, h8, rfl⟩
    · rcases split_app h17 with ⟨_, h16⟩ | ⟨pre7, h7, rfl⟩
      · rcases split_app h16 with ⟨_, h15⟩ | ⟨pre6, h6, rfl⟩
        · rcases split_app h15 with ⟨_, h14⟩ | ⟨pre5, h5, rfl⟩
          · rcases split_app h14 with ⟨_, h13⟩ | ⟨pre4, h4, rfl⟩
            · rcases split_app h13 with ⟨_, h12⟩ | ⟨pre3, h3, rfl⟩
              · rcases split_app h12 with ⟨_, h1⟩ | ⟨pre2, h2, rfl⟩
                · exact submod_wf (pfx := []) HmacHkdf.bsslHmacHkdfMod_ok rfl rfl h1 hro
                · exact submod_wf (pfx := HmacHkdf.bsslHmacHkdfFns)
                    Sha384.boringSha384Mod_ok rfl rfl h2 hro
              · exact submod_wf (pfx := HmacHkdf.bsslHmacHkdfFns ++ Sha384.boringSha384Fns)
                  AesGcm.aesGcmBsslMod_ok rfl rfl h3 hro
            · exact submod_wf (pfx := HmacHkdf.bsslHmacHkdfFns ++ Sha384.boringSha384Fns ++
                AesGcm.aesGcmBsslFns) ChaChaPoly.chaChaPolyBsslMod_ok rfl rfl h4 hro
          · exact submod_wf (pfx := HmacHkdf.bsslHmacHkdfFns ++ Sha384.boringSha384Fns ++
              AesGcm.aesGcmBsslFns ++ ChaChaPoly.chaChaPolyBsslFns)
              X25519.x25519BsslMod_ok rfl rfl h5 hro
        · have hc := Module.checkFnsCallsOk_ok [] [] (HmacHkdf.bsslHmacHkdfFns ++
            Sha384.boringSha384Fns ++ AesGcm.aesGcmBsslFns ++ ChaChaPoly.chaChaPolyBsslFns ++
            X25519.x25519BsslFns) bsslSha512ExtraFns pre6 fn _ sha512Ext_fcOk h6
          exact ⟨Sha512.Ctx.sha512CtxMod_allWf fn (sha512Extra_mem_ctx (h6 ▸ by simp)),
            by simpa [List.map_append] using hc, hro⟩
      · have hm : fn ∈ bsslEd25519ExtraFns := h7 ▸ by simp
        obtain ⟨epre, epost, hesp⟩ := List.append_of_mem (List.mem_of_mem_drop hm)
        have hc := Module.checkFnsCallsOk_ok [] [] (HmacHkdf.bsslHmacHkdfFns ++
          Sha384.boringSha384Fns ++ AesGcm.aesGcmBsslFns ++ ChaChaPoly.chaChaPolyBsslFns ++
          X25519.x25519BsslFns ++ bsslSha512ExtraFns) bsslEd25519ExtraFns pre7 fn _
          ed25519Ext_fcOk h7
        exact ⟨(Ed25519.ed25519Mod_ok.fnsOk epre fn epost hesp).1,
          by simpa [List.map_append] using hc, hro⟩
    · exact submod_wf (pfx := HmacHkdf.bsslHmacHkdfFns ++ Sha384.boringSha384Fns ++
        AesGcm.aesGcmBsslFns ++ ChaChaPoly.chaChaPolyBsslFns ++ X25519.x25519BsslFns ++
        bsslSha512ExtraFns ++ bsslEd25519ExtraFns) P256Ecc.p256BsslMod_ok rfl rfl h8 hro
  · have hc := Module.checkFnsCallsOk_ok [] [] bsslCryptoBaseFns bsslC0ppFns preC fn post
      c0pp_callsOk hC
    exact ⟨c0pp_wf fn (hC ▸ by simp), by simpa [List.map_append] using hc, hro⟩

private theorem sha512CtxEnv_imp_384 {g : Fn} (hg : g ∈ Sha384.boringSha384Fns)
    {xs : Tup Val g.as} {m : Mem 64} {P : Post g.rs} {E : XPost}
    (hG : Sha512.Ctx.sha512CtxEnv g.name g.as g.rs xs m P E) :
    Sha384.boringSha384Env g.name g.as g.rs xs m P E := by
  have hs := Sha384.boringSha384Env_sat
  simp only [Sha384.boringSha384Fns, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | hg
  · exact hs.has_of_noExit_false (.head _) rfl xs m P E hG
  · exact hs.has_of_noExit_false (.tail _ (.head _)) rfl xs m P E hG
  · exact hs.has_of_noExit_false (.tail _ (.tail _ (.head _))) rfl xs m P E hG
  · exact hs.has_of_noExit_false (.tail _ (.tail _ (.tail _ (.head _)))) rfl xs m P E hG
  · repeat' rcases hg with rfl | hg
    all_goals (try subst hg); exact False.elim hG

private theorem sha512CtxCtEnv_imp_384 {g : Fn} (hg : g ∈ Sha384.boringSha384Fns)
    {xs : Tup Val g.as} {m : Mem 64} {tr : LeakTrace} {P : PostG LeakTrace g.rs}
    {E : XPostG LeakTrace} (hG : Sha512.Ctx.sha512CtxCtEnv.call g.name g.as g.rs xs m tr P E) :
    Sha384.boringSha384CtEnv.call g.name g.as g.rs xs m tr P E := by
  simp only [Sha384.boringSha384Fns, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | hg
  · exact hG
  · exact hG
  · exact hG
  · exact hG
  · repeat' rcases hg with rfl | hg
    all_goals (try subst hg); exact False.elim hG

private theorem ed25519Env_imp_x25519 {g : Fn} (hg : g ∈ X25519.x25519BsslFns)
    {xs : Tup Val g.as} {m : Mem 64} {P : Post g.rs} {E : XPost}
    (hG : Ed25519.ed25519Env g.name g.as g.rs xs m P E) :
    X25519.x25519BsslEnv g.name g.as g.rs xs m P E := by
  simp only [X25519.x25519BsslFns, X25519.x25519Mod, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with h | h <;> repeat' rcases h with rfl | h
  all_goals (try subst h); first | exact False.elim hG | exact hG

private theorem mem_x25519_of_ed_t7 {fn : Fn} (h : fn ∈ Ed25519.ed25519Mod.fns.take 7) :
    fn ∈ X25519.x25519BsslFns := by
  simp only [Ed25519.ed25519Mod, List.take, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [X25519.x25519BsslFns, X25519.x25519Mod]

private theorem mem_ed_t7_of_x25519_sig {fn : Fn} (hx : fn ∈ X25519.x25519BsslFns)
    (hsig : (fn.name, fn.as, fn.rs) ∈ Ed25519.ed25519Mod.sigs) :
    fn ∈ Ed25519.ed25519Mod.fns.take 7 := by
  have hdec := hsig
  simp only [X25519.x25519BsslFns, X25519.x25519Mod, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with h | h <;> repeat' rcases h with rfl | h
  all_goals (try subst h)
  all_goals first | (simp [Ed25519.ed25519Mod]; done) | (exfalso; revert hdec; decide)

private theorem lift_wp_core {Γ₀ Γ : Env} {ro : RoState} {Ψ : CodeSpecEnv} {fs : List Fn}
    {fs_r : List SigEntry} {fn : Fn} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hwf : fn.Wf) (hc : fn.callsOk (fs.map Fn.sig ++ [].map Extern.sig) [])
    (hwp : Func.wp (Γ₀.restrict fs_r) fn.body xs m Q X)
    (hcall : ∀ g ∈ fs, ∀ ys m' P E, Γ₀ g.name g.as g.rs ys m' P E → Γ g.name g.as g.rs ys m' P E) :
    Func.wpRoInd ro Γ Ψ fn.body xs m Q X :=
  wp_to_wpRoInd (wp_env_agree_of_callsOk
    (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as)) hc
    (fun _ _ _ hm ys m' P E ⟨_, hG⟩ => by
      simp only [List.map_nil, List.append_nil] at hm; obtain ⟨g, hg, hs⟩ := List.mem_map.mp hm
      rcases Prod.mk.inj hs with ⟨rfl, hr⟩; rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
      exact hcall g hg ys m' P E hG) m hwp)

private theorem lift_ct_core {Γ₀ Γ : WpEnvG LeakTrace} {ro : RoState} {Ψ : CodeSpecEnvG LeakTrace}
    {fs : List Fn} {fn : Fn} {xs : Tup Val fn.as} {m : Mem 64} {tr : LeakTrace}
    {Q : PostG LeakTrace fn.rs} {X : XPostG LeakTrace}
    (hwf : fn.Wf) (hc : fn.callsOk (fs.map Fn.sig ++ [].map Extern.sig) [])
    (hwp : Func.wpGen ObsSem.ct Γ₀ fn.body xs m tr Q X)
    (hcall : ∀ g ∈ fs, ∀ ys m' tr' P E,
      Γ₀.call g.name g.as g.rs ys m' tr' P E → Γ.call g.name g.as g.rs ys m' tr' P E) :
    Func.wpGenRo ro ObsSem.ct Γ Ψ fn.body xs m tr Q X :=
  wpGenCt_to_wpGenRo ro Γ Ψ (wpGen_env_agree_of_callsOk ObsSem.ct_mono
    (hwf Val (fun _ => Unit) (ContG LeakTrace) (fun _ => Unit) xs (Tup.units fn.as)) hc
    (fun _ _ _ hm ys m' tr' P E hG => by
      simp only [List.map_nil, List.append_nil] at hm; obtain ⟨g, hg, hs⟩ := List.mem_map.mp hm
      rcases Prod.mk.inj hs with ⟨rfl, hr⟩; rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
      exact hcall g hg ys m' tr' P E hG) m tr hwp)

private theorem lift_wp_mod {M : Module} {Γ₀ Γ : Env} (hM : ModuleOk Γ₀ M) (hExt : M.externs = [])
    (hEx : M.exits = []) (ro : RoState) (Ψ : CodeSpecEnv) {fn : Fn} (hfn : fn ∈ M.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : bsslCryptoBaseEnv fn.name fn.as fn.rs xs m Q X)
    (hsub : ∀ g ∈ bsslCryptoBaseFns, ∀ {ys m' P E},
      bsslCryptoBaseEnv g.name g.as g.rs ys m' P E → Γ g.name g.as g.rs ys m' P E)
    (hmem : ∀ f ∈ M.fns, f ∈ bsslCryptoBaseFns)
    (heq : ∀ f ∈ M.fns, bsslCryptoBaseEnv f.name f.as f.rs = Γ₀ f.name f.as f.rs) :
    Func.wpRoInd ro Γ Ψ fn.body xs m Q X := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hfn; have hok := hM.fnsOk pre fn post hsp
  rw [heq fn hfn] at hspec; rw [hExt, hEx] at hok
  have hwp := hM.wp_restrict hsp hspec; rw [hExt] at hwp
  exact lift_wp_core hok.1 hok.2.1 hwp fun g hg _ _ _ _ hG =>
    have hm : g ∈ M.fns := hsp ▸ by simp [hg]
    hsub g (hmem g hm) (by rw [heq g hm]; exact hG)

private theorem mem_b1 {f} (h : f ∈ HmacHkdf.bsslHmacHkdfMod.fns) : f ∈ bsslCryptoBaseFns := by
  change f ∈ HmacHkdf.bsslHmacHkdfFns at h; simp [bsslCryptoBaseFns, h]
private theorem mem_b2 {f} (h : f ∈ Sha384.boringSha384Mod.fns) : f ∈ bsslCryptoBaseFns := by
  change f ∈ Sha384.boringSha384Fns at h; simp [bsslCryptoBaseFns, h]
private theorem mem_b3 {f} (h : f ∈ AesGcm.aesGcmBsslMod.fns) : f ∈ bsslCryptoBaseFns := by
  change f ∈ AesGcm.aesGcmBsslFns at h; simp [bsslCryptoBaseFns, h]
private theorem mem_b4 {f} (h : f ∈ ChaChaPoly.chaChaPolyBsslMod.fns) : f ∈ bsslCryptoBaseFns := by
  change f ∈ ChaChaPoly.chaChaPolyBsslFns at h; simp [bsslCryptoBaseFns, h]
private theorem mem_b5 {f} (h : f ∈ X25519.x25519BsslMod.fns) : f ∈ bsslCryptoBaseFns := by
  change f ∈ X25519.x25519BsslFns at h; simp [bsslCryptoBaseFns, h]
private theorem mem_b8 {f} (h : f ∈ P256Ecc.p256BsslMod.fns) : f ∈ bsslCryptoBaseFns := by
  change f ∈ P256Ecc.p256BsslFns at h; simp [bsslCryptoBaseFns, h]

public theorem bsslCryptoBase_wpRoInd (ro : RoState) (Ψ : CodeSpecEnv)
    {Γ : Env} (hsub : ∀ g as bs xs m P E,
      (∃ fn ∈ bsslCryptoBaseFns, g = fn.name ∧ as = fn.as ∧ bs = fn.rs) →
      bsslCryptoBaseEnv g as bs xs m P E → Γ g as bs xs m P E)
    {fn : Fn} (hfn : fn ∈ bsslCryptoBaseFns) {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} {X : XPost} (hspec : bsslCryptoBaseEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wpRoInd ro Γ Ψ fn.body xs m Q X := by
  have hs' : ∀ g ∈ bsslCryptoBaseFns, ∀ {ys m' P E},
      bsslCryptoBaseEnv g.name g.as g.rs ys m' P E → Γ g.name g.as g.rs ys m' P E :=
    fun g hg ys m' P E h => hsub _ _ _ ys m' P E ⟨g, hg, rfl, rfl, rfl⟩ h
  rw [bsslCryptoBaseFns] at hfn
  rcases List.mem_append.mp hfn with h17 | h8
  · rcases List.mem_append.mp h17 with h16 | h7
    · rcases List.mem_append.mp h16 with h15 | h6
      · rcases List.mem_append.mp h15 with h14 | h5
        · rcases List.mem_append.mp h14 with h13 | h4
          · rcases List.mem_append.mp h13 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact lift_wp_mod HmacHkdf.bsslHmacHkdfMod_ok rfl rfl ro Ψ h1 hspec hs'
                  (fun _ => mem_b1) (fun _ hf => disp1 (List.mem_map_of_mem hf) _ _ _ _ _ _ _ _)
              · exact lift_wp_mod Sha384.boringSha384Mod_ok rfl rfl ro Ψ h2 hspec hs'
                  (fun _ => mem_b2) (fun _ hf => disp2 (List.mem_map_of_mem hf) _ _ _ _ _ _ _ _)
            · exact lift_wp_mod AesGcm.aesGcmBsslMod_ok rfl rfl ro Ψ h3 hspec hs'
                (fun _ => mem_b3) (fun _ hf => disp3 (List.mem_map_of_mem hf) _ _ _ _ _ _ _ _)
          · exact lift_wp_mod ChaChaPoly.chaChaPolyBsslMod_ok rfl rfl ro Ψ h4 hspec hs'
              (fun _ => mem_b4) (fun _ hf => disp4 (List.mem_map_of_mem hf) _ _ _ _ _ _ _ _)
        · exact lift_wp_mod X25519.x25519BsslMod_ok rfl rfl ro Ψ h5 hspec hs'
            (fun _ => mem_b5) (fun _ hf => disp5 (List.mem_map_of_mem hf) _ _ _ _ _ _ _ _)
      · obtain ⟨pre, post, hsp⟩ := List.append_of_mem h6
        obtain ⟨sp, st, hctx⟩ := List.append_of_mem (sha512Extra_mem_ctx h6)
        rw [bsslCryptoBaseEnv, disp6 (List.mem_map_of_mem h6)] at hspec
        have hok := Sha512.Ctx.sha512CtxMod_ok.fnsOk sp fn st hctx
        have hc := Module.checkFnsCallsOk_ok [] [] Sha384.boringSha384Fns bsslSha512ExtraFns pre fn
          post sha512Ext_cOk hsp
        exact lift_wp_core (fs := Sha384.boringSha384Fns ++ pre) hok.1 (by simpa using hc)
          (by simpa [Sha512.Ctx.sha512CtxMod] using
            Sha512.Ctx.sha512CtxMod_ok.wp_restrict hctx hspec)
          fun g hg _ _ _ _ hG => by
            rcases List.mem_append.mp hg with h384 | hp
            · exact hs' g (by simp [bsslCryptoBaseFns, h384]) (by
                rw [bsslCryptoBaseEnv, disp2 (List.mem_map_of_mem h384)]
                exact sha512CtxEnv_imp_384 h384 hG)
            · have he : g ∈ bsslSha512ExtraFns := hsp ▸ List.mem_append_left _ hp
              exact hs' g (by simp [bsslCryptoBaseFns, he])
                (by rw [bsslCryptoBaseEnv, disp6 (List.mem_map_of_mem he)]; exact hG)
    · obtain ⟨pre, post, hsp⟩ := List.append_of_mem h7
      obtain ⟨ep, et, hed⟩ := List.append_of_mem (List.mem_of_mem_drop h7)
      rw [bsslCryptoBaseEnv, disp7 (List.mem_map_of_mem h7)] at hspec
      have hok := Ed25519.ed25519Mod_ok.fnsOk ep fn et hed
      have hc := Module.checkFnsCallsOk_ok [] [] X25519.x25519BsslFns bsslEd25519ExtraFns pre fn
        post ed25519Ext_cOk hsp
      exact lift_wp_core (fs := X25519.x25519BsslFns ++ pre) hok.1 (by simpa using hc)
        (by simpa [Ed25519.ed25519Mod] using Ed25519.ed25519Mod_ok.wp_restrict hed hspec)
        fun g hg _ _ _ _ hG => by
          rcases List.mem_append.mp hg with hx | hp
          · exact hs' g (by simp [bsslCryptoBaseFns, hx]) (by
              rw [bsslCryptoBaseEnv, disp5 (List.mem_map_of_mem hx)]
              exact ed25519Env_imp_x25519 hx hG)
          · have he : g ∈ bsslEd25519ExtraFns := hsp ▸ List.mem_append_left _ hp
            exact hs' g (by simp [bsslCryptoBaseFns, he])
              (by rw [bsslCryptoBaseEnv, disp7 (List.mem_map_of_mem he)]; exact hG)
  · exact lift_wp_mod P256Ecc.p256BsslMod_ok rfl rfl ro Ψ h8 hspec hs'
      (fun _ => mem_b8) (fun _ hf => disp8 (List.mem_map_of_mem hf) _ _ _ _ _ _ _ _)

private theorem lift_ct_mod {M : Module} {Γ_fn : Env} {Γ₀ Γ : WpEnvG LeakTrace}
    (hM : ModuleOk Γ_fn M) (hExt : M.externs = []) (hEx : M.exits = [])
    (hct : ∀ fn ∈ M.fns, ∀ xs m tr Q X,
      Γ₀.call fn.name fn.as fn.rs xs m tr Q X → Func.wpGen ObsSem.ct Γ₀ fn.body xs m tr Q X)
    (ro : RoState) (Ψ : CodeSpecEnvG LeakTrace) {fn : Fn} (hfn : fn ∈ M.fns) {xs : Tup Val fn.as}
    {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace fn.rs} {X : XPostG LeakTrace}
    (hspec : Γ₀.call fn.name fn.as fn.rs xs m tr Q X)
    (hsub : ∀ g ∈ bsslCryptoBaseFns, ∀ {ys m' tr' P E},
      bsslCryptoBaseCtEnv.call g.name g.as g.rs ys m' tr' P E →
      Γ.call g.name g.as g.rs ys m' tr' P E)
    (hmem : ∀ f ∈ M.fns, f ∈ bsslCryptoBaseFns)
    (himp : ∀ f ∈ M.fns, ∀ ys m' tr' P E, Γ₀.call f.name f.as f.rs ys m' tr' P E →
      bsslCryptoBaseCtEnv.call f.name f.as f.rs ys m' tr' P E) :
    Func.wpGenRo ro ObsSem.ct Γ Ψ fn.body xs m tr Q X := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hfn; have hok := hM.fnsOk pre fn post hsp
  rw [hExt, hEx] at hok
  exact lift_ct_core hok.1 hok.2.1 (hct fn hfn xs m tr Q X hspec) fun g hg _ _ _ _ _ hG =>
    have hm : g ∈ M.fns := hsp ▸ by simp [hg]
    hsub g (hmem g hm) (himp g hm _ _ _ _ _ hG)

public theorem bsslCryptoBase_ct_wpGenRo (ro : RoState) (Ψ : CodeSpecEnvG LeakTrace)
    {Γ : WpEnvG LeakTrace} (hsub : ∀ g as bs xs m tr P E,
      (∃ fn ∈ bsslCryptoBaseFns, g = fn.name ∧ as = fn.as ∧ bs = fn.rs) →
      bsslCryptoBaseCtEnv.call g as bs xs m tr P E → Γ.call g as bs xs m tr P E)
    {fn : Fn} (hfn : fn ∈ bsslCryptoBaseFns) {xs : Tup Val fn.as} {m : Mem 64} {tr : LeakTrace}
    {Q : PostG LeakTrace fn.rs} {X : XPostG LeakTrace}
    (hspec : bsslCryptoBaseCtEnv.call fn.name fn.as fn.rs xs m tr Q X) :
    Func.wpGenRo ro ObsSem.ct Γ Ψ fn.body xs m tr Q X := by
  have hs' : ∀ g ∈ bsslCryptoBaseFns, ∀ {ys m' tr' P E},
      bsslCryptoBaseCtEnv.call g.name g.as g.rs ys m' tr' P E →
      Γ.call g.name g.as g.rs ys m' tr' P E :=
    fun g hg ys m' tr' P E h => hsub _ _ _ ys m' tr' P E ⟨g, hg, rfl, rfl, rfl⟩ h
  rw [bsslCryptoBaseFns] at hfn
  rcases List.mem_append.mp hfn with h17 | h8
  · rcases List.mem_append.mp h17 with h16 | h7
    · rcases List.mem_append.mp h16 with h15 | h6
      · rcases List.mem_append.mp h15 with h14 | h5
        · rcases List.mem_append.mp h14 with h13 | h4
          · rcases List.mem_append.mp h13 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact lift_ct_mod HmacHkdf.bsslHmacHkdfMod_ok rfl rfl
                  (fun f hf => let ⟨p, q, h⟩ := List.append_of_mem hf
                    (HmacHkdf.bsslHmacHkdfMod_ct_ok.fnsOk p f q h).2.2) ro Ψ h1
                  (by dsimp only [bsslCryptoBaseCtEnv] at hspec
                      rwa [disp1 (List.mem_map_of_mem h1)] at hspec) hs' (fun _ => mem_b1)
                  (fun _ hf _ _ _ _ _ h => by
                    change bsslDispatch8 _ _ _ _ _ _ _ _ _; rwa [disp1 (List.mem_map_of_mem hf)])
              · exact lift_ct_mod Sha384.boringSha384Mod_ok rfl rfl
                  (fun f hf => let ⟨p, q, h⟩ := List.append_of_mem hf
                    (Sha384.boringSha384Mod_ct_ok.fnsOk p f q h).2.2) ro Ψ h2
                  (by dsimp only [bsslCryptoBaseCtEnv] at hspec
                      rwa [disp2 (List.mem_map_of_mem h2)] at hspec) hs' (fun _ => mem_b2)
                  (fun _ hf _ _ _ _ _ h => by
                    change bsslDispatch8 _ _ _ _ _ _ _ _ _; rwa [disp2 (List.mem_map_of_mem hf)])
            · exact lift_ct_mod AesGcm.aesGcmBsslMod_ok rfl rfl
                (fun f hf => let ⟨p, q, h⟩ := List.append_of_mem hf
                  (AesGcm.aesGcmBsslMod_ct_ok.fnsOk p f q h).2.2) ro Ψ h3
                (by dsimp only [bsslCryptoBaseCtEnv] at hspec
                    rwa [disp3 (List.mem_map_of_mem h3)] at hspec) hs' (fun _ => mem_b3)
                (fun _ hf _ _ _ _ _ h => by
                  change bsslDispatch8 _ _ _ _ _ _ _ _ _; rwa [disp3 (List.mem_map_of_mem hf)])
          · exact lift_ct_mod ChaChaPoly.chaChaPolyBsslMod_ok rfl rfl
              (fun f hf => let ⟨p, q, h⟩ := List.append_of_mem hf
                (ChaChaPoly.chaChaPolyBsslMod_ct_ok.fnsOk p f q h).2.2) ro Ψ h4
              (by dsimp only [bsslCryptoBaseCtEnv] at hspec
                  rwa [disp4 (List.mem_map_of_mem h4)] at hspec) hs' (fun _ => mem_b4)
              (fun _ hf _ _ _ _ _ h => by
                change bsslDispatch8 _ _ _ _ _ _ _ _ _; rwa [disp4 (List.mem_map_of_mem hf)])
        · dsimp only [bsslCryptoBaseCtEnv] at hspec; rw [disp5 (List.mem_map_of_mem h5)] at hspec
          rcases hspec with hX | hEd
          · exact lift_ct_mod X25519.x25519BsslMod_ok rfl rfl X25519.x25519BsslMod_ct_ok
              ro Ψ h5 hX hs' (fun _ => mem_b5)
              (fun _ hf _ _ _ _ _ h => by
                change bsslDispatch8 _ _ _ _ _ _ _ _ _; rw [disp5 (List.mem_map_of_mem hf)]
                exact Or.inl h)
          · obtain ⟨ep, et, ht7⟩ := List.append_of_mem (mem_ed_t7_of_x25519_sig h5
              (Ed25519.ed25519CtEnv_only_mod_sigs fn.name fn.as fn.rs xs m tr Q X hEd))
            have hed : Ed25519.ed25519Mod.fns = ep ++ fn :: (et ++ bsslEd25519ExtraFns) := by
              have := (List.take_append_drop 7 Ed25519.ed25519Mod.fns).symm
              rw [ht7] at this; simpa [bsslEd25519ExtraFns, List.append_assoc] using this
            have hok := Ed25519.ed25519Mod_ct_ok.fnsOk ep fn (et ++ bsslEd25519ExtraFns) hed
            exact lift_ct_core hok.1 hok.2.1 (hok.2.2 xs m tr Q X hEd) fun g hg _ _ _ _ _ hG => by
              have hgx := mem_x25519_of_ed_t7 (ht7 ▸ List.mem_append_left _ hg)
              exact hs' g (by simp [bsslCryptoBaseFns, hgx]) (by
                change bsslDispatch8 _ _ _ _ _ _ _ _ _; rw [disp5 (List.mem_map_of_mem hgx)]
                exact Or.inr hG)
      · obtain ⟨pre, post, hsp⟩ := List.append_of_mem h6
        obtain ⟨sp, st, hctx⟩ := List.append_of_mem (sha512Extra_mem_ctx h6)
        have hok := Sha512.Ctx.sha512CtxMod_ct_ok.fnsOk sp fn st hctx
        have hc := Module.checkFnsCallsOk_ok [] [] Sha384.boringSha384Fns bsslSha512ExtraFns pre fn
          post sha512Ext_cOk hsp
        exact lift_ct_core (fs := Sha384.boringSha384Fns ++ pre) hok.1 (by simpa using hc)
          (hok.2.2 xs m tr Q X (by dsimp only [bsslCryptoBaseCtEnv] at hspec
                                   rwa [disp6 (List.mem_map_of_mem h6)] at hspec))
          fun g hg _ _ _ _ _ hG => by
            rcases List.mem_append.mp hg with h384 | hp
            · exact hs' g (by simp [bsslCryptoBaseFns, h384]) (by
                change bsslDispatch8 _ _ _ _ _ _ _ _ _; rw [disp2 (List.mem_map_of_mem h384)]
                exact sha512CtxCtEnv_imp_384 h384 hG)
            · have he : g ∈ bsslSha512ExtraFns := hsp ▸ List.mem_append_left _ hp
              exact hs' g (by simp [bsslCryptoBaseFns, he])
                (by change bsslDispatch8 _ _ _ _ _ _ _ _ _; rwa [disp6 (List.mem_map_of_mem he)])
    · obtain ⟨pre, post, hsp⟩ := List.append_of_mem h7
      obtain ⟨ep, et, hed⟩ := List.append_of_mem (List.mem_of_mem_drop h7)
      have hok := Ed25519.ed25519Mod_ct_ok.fnsOk ep fn et hed
      have hc := Module.checkFnsCallsOk_ok [] [] X25519.x25519BsslFns bsslEd25519ExtraFns pre fn
        post ed25519Ext_cOk hsp
      exact lift_ct_core (fs := X25519.x25519BsslFns ++ pre) hok.1 (by simpa using hc)
        (hok.2.2 xs m tr Q X (by dsimp only [bsslCryptoBaseCtEnv] at hspec
                                 rwa [disp7 (List.mem_map_of_mem h7)] at hspec))
        fun g hg _ _ _ _ _ hG => by
          rcases List.mem_append.mp hg with hx | hp
          · exact hs' g (by simp [bsslCryptoBaseFns, hx]) (by
              change bsslDispatch8 _ _ _ _ _ _ _ _ _; rw [disp5 (List.mem_map_of_mem hx)]
              exact Or.inr hG)
          · have he : g ∈ bsslEd25519ExtraFns := hsp ▸ List.mem_append_left _ hp
            exact hs' g (by simp [bsslCryptoBaseFns, he])
              (by change bsslDispatch8 _ _ _ _ _ _ _ _ _; rwa [disp7 (List.mem_map_of_mem he)])
  · exact lift_ct_mod P256Ecc.p256BsslMod_ok rfl rfl
      (fun f hf => let ⟨p, q, h⟩ := List.append_of_mem hf
        (P256Ecc.p256BsslMod_ct_ok.fnsOk p f q h).2.2) ro Ψ h8
      (by dsimp only [bsslCryptoBaseCtEnv] at hspec
          rwa [disp8 (List.mem_map_of_mem h8)] at hspec) hs' (fun _ => mem_b8)
      (fun _ hf _ _ _ _ _ h => by
        change bsslDispatch8 _ _ _ _ _ _ _ _ _; rwa [disp8 (List.mem_map_of_mem hf)])

/-! ## 5. FrameCalc Memory Refinement Predicates & `fc_unfold` Registrations -/

fc_unfold CbsMem
fc_unfold CbbMem
fc_unfold BioMemState
fc_unfold AeadCtxMem
fc_unfold TranscriptMem
fc_unfold HsStructMem
fc_unfold HsMem
fc_unfold ServerCtxMem

/-! ## 6. `<= std3` Audits (All `Base` + `BoringSsl.Spec` Exported Theorems) -/

public theorem bssl_spec_all_std3 : True := by
  have _ := @BoringTranscript.getHash_length; have _ := @rotateTrafficSecret_length
  have _ := @ksState_matches_computeKeySchedule; have _ := @certVerifySigInput_length
  have _ := @zeroizeKs_allZero; have _ := @ssl_dead_absorbing; have _ := @ssl_fail_closed_zeroizes
  have _ := @srv_dead_absorbing; have _ := @srv_fail_closed_zeroizes
  have _ := @kat_downgrade_sentinel_rejected; have _ := @kat_bssl_record_seal_max_seq
  have _ := @kat_bssl_record_seal_overflow; have _ := @CbsSpec.getU8_short_none
  have _ := @CbsSpec.getU16_short_none; have _ := @CbsSpec.getU24_short_none
  have _ := @CbsSpec.getBytes_short_none; have _ := @CbbSpec.addBytes_overflow_fail_closed
  have _ := @CbbSpec.err_sticky; have _ := @CbsSpec.getU8_addU8_roundtrip
  have _ := @CbsSpec.getU16_addU16_roundtrip; have _ := @CbsSpec.getU24_addU24_roundtrip
  have _ := @CbsSpec.getBytes_append_roundtrip; have _ := @CbsSpec.cbb_u8_len_prefixed_roundtrip
  have _ := @CbsSpec.cbb_u16_len_prefixed_roundtrip; have _ := @BoringTranscript.update_append
  have _ := @BoringTranscript.updateForHrr_none_of_uninit
  have _ := @BoringTranscript.updateForHrr_spec
  have _ := @BufferedTranscript.initHash_clears_buffer
  have _ := @BufferedTranscript.updateForHrr_simulates; have _ := @tls13UnpadScanBssl_eq_unpad
  have _ := @tlsRecordOpenBssl_short_decode_error; have _ := @tlsRecordOpenBssl_bad_outer_type
  have _ := @tlsRecordOpenBssl_bad_version; have _ := @tlsRecordOpenBssl_wire_overflow
  have _ := @tlsRecordOpenBssl_seal_roundtrip; have _ := @tlsRecordOpenBssl_all_zero_decrypt_error
  have _ := @ksInit_secret_length; have _ := @ksAdvance_secret_length
  have _ := @ksDeriveHandshake_lengths; have _ := @ksDeriveApplication_lengths
  have _ := @ksDeriveResumption_length; have _ := @ksFinishedMac_length
  have _ := @ksRotateTrafficKey_max_reject; have _ := @ksRotateTrafficKey_ok_spec
  have _ := @zeroizeKs_idempotent; have _ := @post_hs_dead_absorbing
  have _ := @post_hs_app_data_resets_ku; have _ := @post_hs_ku_overflow_fail_closed
  have _ := @post_hs_ku_bad_req_illegal_param; have _ := @tls13ClientStep_second_hrr_rejected
  have _ := @tls13ClientStep_hrr_cipher_lock; have _ := @tls13ServerStep_hrr_cipher_lock
  have _ := @tls13ServerStep_hrr_no_ks_rejected; have _ := @ed25519ScalarIsCanonicalLimbs_iff_lt_edL
  have _ := @ed25519VerifySpec_requires_canonical; have _ := @derGetTlv_rejects_indefinite
  have _ := @derGetTlv_rejects_noncanonical_81; have _ := @derGetTlv_rejects_noncanonical_82
  have _ := @derGetTlv_encode_roundtrip; have _ := @extractSpkiEd25519Pub32_length
  have _ := @extractEd25519Cert_pub_length; have _ := @verifyEd25519CertDer_pub_length
  have _ := @verifyEd25519CertChain_empty_none; have _ := @verifyEd25519CertChain_too_long_none
  have _ := @verifyEd25519CertChain_pub_length; trivial

public theorem bv64_signExtend_two : BitVec.signExtend 64 (2 : BitVec 32) = 2#64 := by decide
public theorem bv_ult_true_lt {i n : BitVec 64} (h : BitVec.ult i n = true) :
    i.toNat < n.toNat := by simp only [BitVec.ult, decide_eq_true_eq] at h; exact h
public theorem bv_ult_false_le {i n : BitVec 64} (h : BitVec.ult i n = false) :
    n.toNat ≤ i.toNat := by simp only [BitVec.ult, decide_eq_false_iff_not] at h; omega


public theorem c0ArrToBytes_bytesToC0Arr (n : Nat) (bs : List UInt8) (h : bs.length = n) :
    c0ArrToBytes (c0ScalarToBytes 1 8) (bytesToC0Arr n bs h) = bs := by
  simp only [c0ArrToBytes, bytesToC0Arr]
  induction bs generalizing n with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.map_cons, List.flatMap_cons]
    have hb : c0ScalarToBytes 1 8 b.toBitVec = [b] := by
      rw [c0ScalarToBytes, toBytes_1_bv8, UInt8.toNat_toBitVec, UInt8.ofNat_toNat]
    rw [hb, List.singleton_append]
    exact congrArg (b :: ·) (ih tl.length rfl)

public theorem c0ArrToBytes_c0ArrZero (n : Nat) :
    c0ArrToBytes (c0ScalarToBytes 1 8) (c0ArrZero n) = List.replicate n 0 :=
  c0ArrToBytes_bytesToC0Arr n (List.replicate n 0) List.length_replicate

public theorem c0ArrToByteList_length {n : Nat} (xs : C0Arr (BitVec 8) n) :
    (c0ArrToByteList xs).length = n := by
  simpa [c0ArrToByteList] using c0ArrToBytes_bits_length 1 8 n xs

public theorem sep_slice_repack (p : BitVec 64) (bs newMid bs' : List UInt8) (len off n : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = len) (hmid : newMid.length = n)
    (hfit : off + n ≤ len) (hmax : len < 2 ^ 64)
    (heq : bs.take off ++ newMid ++ bs.drop (off + n) = bs')
    (hm : (Eq (newMid.At (p + BitVec.ofNat 64 off)) ⋆
      (Eq ((bs.drop (off + n)).At (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆
        (Eq ((bs.take off).At p) ⋆ R))) m) :
    (Eq (bs'.At p) ⋆ R) m := by
  have hpfl : (bs.take off).length = off := List.length_take_of_le (by omega)
  have h2l : newMid.length + (bs.drop (off + n)).length ≤ 2 ^ 64 := by
    simp only [hmid, List.length_drop, hlen]; omega
  have htot : (bs.take off).length + (newMid ++ bs.drop (off + n)).length ≤ 2 ^ 64 := by
    simp only [List.length_append, hpfl, hmid, List.length_drop, hlen]; omega
  rw [← heq, List.append_assoc, Mem.At_append_sep _ _ p htot, hpfl,
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 off) h2l, hmid]
  fperm hm

public theorem bssl_lp64_structs_sizeof :
    CBS.sizeof = 16 ∧ cbb_buffer_st.sizeof = 32 ∧ cbb_child_st.sizeof = 24 ∧
    CBB.sizeof = 48 ∧ SHA256_CTX.sizeof = 112 ∧ SHA512_CTX.sizeof = 208 ∧
    EVP_MD.sizeof = 56 ∧ EVP_MD_CTX.sizeof = 264 ∧ EVP_AEAD.sizeof = 72 ∧
    EVP_AEAD_CTX.sizeof = 576 ∧ BIO_METHOD.sizeof = 72 ∧ SSL_TRANSCRIPT.sizeof = 248 ∧
    SSL_AEAD_CTX.sizeof = 608 ∧ SSL_PROTOCOL_METHOD.sizeof = 40 ∧
    SSL_X509_METHOD.sizeof = 40 ∧ BSSL_BIO_MEM.sizeof = 40 ∧
    BSSL_SERVER_CRED.sizeof = 80 ∧ SSL_HANDSHAKE.sizeof = 2752 ∧
    SSL_SERVER_CTX.sizeof = 2880 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#assert_std3 c0ArrToBytes_bytesToC0Arr
#assert_std3 c0ArrToBytes_c0ArrZero
#assert_std3 c0ArrToByteList_length
#assert_std3 sep_slice_repack
#assert_std3 bssl_lp64_structs_sizeof

#assert_std3 bv8_zext32_eq_zero
#assert_std3 bv8_zext32_ne_zero
#assert_std3 bv_zext_toNat
#assert_std3 bv64_ofInt_eq_ofNat
#assert_std3 bv64_signExtend_zero
#assert_std3 bv64_signExtend_one
#assert_std3 bv64_signExtend_two
#assert_std3 bv64_signExtend_eight
#assert_std3 bv_ult_true_lt
#assert_std3 bv_ult_false_le
#assert_std3 bv64_ct_nz_indicator
#assert_std3 toBytes_1_bv8
#assert_std3 byte_At_eq_cell_i8
#assert_std3 roState_empty_extends
#assert_std3 wp_to_wpRoInd
#assert_std3 wpGen_env_agree_of_callsOk
#assert_std3 wpGen_to_wpGenRo
#assert_std3 wpGenCt_to_wpGenRo
#assert_std3 wpRoInd_loop1
#assert_std3 wpGenRo_loop1
#assert_std3 sep_slice_focus
#assert_std3 loadVal_bits_mem_off
#assert_std3 loadVal_bits_ro_off
#assert_std3 storeOk_bits_mem_off
#assert_std3 load_byte_off_ro
#assert_std3 load_byte_off_ro_mem
#assert_std3 store_byte_off
#assert_std3 roConformsAt_roAddr
#assert_std3 roConformsAt_roAddr_byName
#assert_std3 roMethodField_load
#assert_std3 bsslTls13FullMod_calls_ro_wf_ok
#assert_std3 bsslCryptoBase_wpRoInd
#assert_std3 bsslCryptoBase_ct_wpGenRo
#assert_std3 bssl_spec_all_std3

end LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
