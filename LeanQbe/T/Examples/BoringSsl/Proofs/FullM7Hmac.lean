/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Helpers
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.pm_valid_cipher
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Read-Only Memory Lifting for `pm_hmac_hash` in `bsslTls13M7Env` (`Proofs.FullM7Hmac`)

Lifts `hmac_sha256` and `hmac_sha384` (from `HmacHkdf` and `Sha384`) over `BytesReadable`
inputs framed only against the scratch workspace `region work`, and proves
`bsslTls13M7Env_has_pm_hmac_hash : (bsslTls13M7Env Ψ ro).Has "pm_hmac_hash" (pmHmacHashSpec ro)`
(`<= std3`, `0` `public section`, `0` `._unsafe_rec`, `0` `sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Hmac

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13 LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Full
open LeanQbe.T.Examples.BoringSsl.Src.FullM7
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
open scoped LeanQbe.T.FC

private abbrev M7E := bsslTls13M7Env
private abbrev bv64 := BitVec.ofNat 64
private abbrev FBR := FrameBytesReadable
private abbrev M512 := Sha512.maxMsgBytes

private theorem bv_aa (w a b c : BitVec 64) (h : a + b = c) : w + a + b = w + c := by
  rw [BitVec.add_assoc, h]

private theorem hcall {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {as bs rs : List Ty} {f : Sym}
    {hint : InlineHint} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64} {S : Spec as bs} (hG : Γ.Has f S)
    (hS : S (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (as := as) (bs := bs) (hint := hint) args k) m :=
  FC.Head.head_wpRoInd_call rfl (hG _ _ _ _ hS)

local macro "mem_list" : tactic =>
  `(tactic| repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

private noncomputable def pCryE : WpEnvG (Unit × LeakTrace) :=
  (WpEnvG.ofEnv bsslCryptoBaseEnv).Prod bsslCryptoBaseCtEnv

private abbrev ProdS : ObsSem (Unit × LeakTrace) := ObsSem.plain.prod ObsSem.ct
private def stDisj (m : Mem 64) (t : Ty) (a : BitVec 64) : Prop :=
  ∀ i < t.bytes, (a + bv64 i) ∉ m
private def domEq (m₁ m₂ : Mem 64) : Prop := ∀ k : BitVec 64, k ∈ m₁ ↔ k ∈ m₂

private theorem nmem_ie {a b : Mem 64} (hd : a.inter b = ∅) {k : BitVec 64} (ha : k ∈ a) :
    k ∉ b := fun hb => by
  have h0 := eq_empty_iff_forall_not_mem.mp hd k
  rw [inter_eq, mem_inter_iff] at h0; exact h0 ⟨ha, hb⟩

private theorem sepEq {m₁ m₂ m : Mem 64} :
    (Eq m₁ ⋆ Eq m₂) m ↔ m = m₁.union m₂ ∧ m₁.inter m₂ = ∅ :=
  ⟨fun h => by rcases sep_iff.mp h with ⟨_, _, rfl, hd, rfl, rfl⟩; exact ⟨rfl, hd⟩,
   fun ⟨h1, hd⟩ => h1 ▸ sep_iff.mpr ⟨m₁, m₂, rfl, hd, rfl, rfl⟩⟩

private theorem stOkU {m_wr m_read : Mem 64} {t : Ty} {a : BitVec 64}
    (hok : storeOk (m_wr.union m_read) t a) (hdisj : stDisj m_read t a) : storeOk m_wr t a := by
  rcases hok with ⟨_, hi⟩; rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
  rcases hi with ⟨bs, hbs, _⟩; rw [mem_loadBytes_def] at hbs; refine ⟨Int.ofBytes bs, ?_⟩
  rw [mem_loadInt_def, show m_wr.loadBytes a t.bytes = some bs from ?_]; rfl
  rw [mem_loadBytes_def, ← hbs]; congr 1; apply List.map_congr_left; intro j hj
  have hn := getElem?_eq_none (hdisj j (List.mem_range.mp hj))
  change m_wr[a + bv64 j]? = (m_wr.union m_read)[a + bv64 j]?
  rw [union_eq, getElem?_union, hn, Option.none_or]

private theorem domEq_storeMem {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (hok : storeOk m t a) : domEq (storeMem m t a v) m := by
  rcases hok with ⟨_, hi⟩; rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
  rcases hi with ⟨bs, hbs, _⟩; intro k; dsimp only [storeMem]
  rw [mem_storeInt_def, mem_storeBytes_def, union_eq, mem_union_iff]
  refine ⟨fun hk => hk.elim id fun hat => ?_, Or.inl⟩
  rw [mem_At_iff] at hat; rcases hat with ⟨idx, hidx, rfl⟩
  rw [Int.toBytes_length] at hidx; exact Mem.mem_of_loadBytes hbs hidx

private theorem lv_mono {m₁ m₂ : Mem 64}
    (hsub : ∀ (k : BitVec 64) (b : UInt8), m₁[k]? = some b → m₂[k]? = some b)
    {t : Ty} {a : BitVec 64} {v : Val t} (h : loadVal m₁ t a = some v) :
    loadVal m₂ t a = some v := by
  unfold loadVal at h ⊢; cases hli : m₁.loadInt a t.bytes with
  | none => simp [hli] at h
  | some _ => rw [loadInt_mono_submap hsub hli]; simpa [hli] using h

private theorem u_sub_ro {roMem m_wr m_frame m_read : Mem 64} (hdisj_wf : m_wr.inter m_frame = ∅)
    (hread : ∀ (k : BitVec 64) (b : UInt8), m_read[k]? = some b →
      (roLoadMem roMem (m_wr.union m_frame))[k]? = some b) :
    ∀ (k : BitVec 64) (b : UInt8), (m_wr.union m_read)[k]? = some b →
      (roLoadMem roMem (m_wr.union m_frame))[k]? = some b := by
  intro k b hk; rw [union_eq, getElem?_union] at hk; cases hr : m_read[k]? with
  | some _ => rw [hr, Option.some_or] at hk; cases hk; exact hread k _ hr
  | none =>
    rw [hr, Option.none_or] at hk
    have hnotf := nmem_ie hdisj_wf (k := k) (mem_iff_isSome_getElem?.mpr (by simp [hk]))
    rw [roLoadMem, union_eq, getElem?_union, union_eq, getElem?_union, getElem?_eq_none hnotf,
      Option.none_or, hk, Option.some_or]

private theorem rd_pres {roMem m_wr m_wr' m_frame m_read : Mem 64} (hd : domEq m_wr' m_wr)
    (hdisj_wr : m_wr.inter m_read = ∅)
    (hread : ∀ (k : BitVec 64) (b : UInt8), m_read[k]? = some b →
      (roLoadMem roMem (m_wr.union m_frame))[k]? = some b) :
    ∀ (k : BitVec 64) (b : UInt8), m_read[k]? = some b →
      (roLoadMem roMem (m_wr'.union m_frame))[k]? = some b := fun k b hk => by
  have hnotw : k ∉ m_wr := fun hw =>
    nmem_ie hdisj_wr hw (mem_iff_isSome_getElem?.mpr (by simp [hk]))
  have h0 := hread k b hk
  rw [roLoadMem, union_eq, getElem?_union, union_eq, getElem?_union] at h0 ⊢
  rw [getElem?_eq_none hnotw] at h0
  rw [getElem?_eq_none (fun hw' => hnotw ((hd k).mp hw'))]; exact h0

private theorem op_ct_ne {sig rs : List Ty} (c : OpCode sig rs) (args : Tup Val sig)
    (tr : LeakTrace) {p : Tup Val rs → LeakTrace → Prop} (hd : SemExt.OpCode.isDoitSafe c = true)
    (h : c.wp args (fun r => ObsSem.ct.onLet c args tr (fun tr' => p r tr'))) :
    ∃ r tr', p r tr' ∧ List.IsPrefix tr tr' := by
  cases c with
  | copy _ | declassify _ | neg _ | not _ | bswap _ | clz _ | cls _ | rbit _ | ctz _ | popcnt _
    | zext _ _ | sext _ _ | trunc _ _ | ofBool _ | unpair _ _ | bitcast _ _ _ | shufd _ _
    | vmovemask _ | splat _ _ | extractLane _ _ _ | add _ | sub _ | mul _ | and _ | or _ | xor _
    | shl _ | lshr _ | ashr _ | rotl _ | rotr _ | umulw _ | smulw _ | mkpair _ _ | shufb _
    | alignr _ _ | blendw _ _ | sha256msg1 | sha256msg2 | pcmpMask _ _ | insertLane _ _ _
    | perm128 _ _ | permd _ _ | ternlog _ _ | fshl _ | fshr _ | select _ | addc _ | subb _
    | sha256rnds2 => exact ⟨_, tr, h.2, List.prefix_refl tr⟩
  | prefetch _ => exact ⟨_, tr ++ [.prefetch args.1], h.2, ⟨[.prefetch args.1], rfl⟩⟩
  | cmp _ _ _ hEq | blend _ _ hEq => subst hEq; exact ⟨_, tr, h.2, List.prefix_refl tr⟩
  | fneg _ | fabs _ | uitofp _ _ | sitofp _ _ | fsqrt _ | fptoui _ _ | fptosi _ _ | fcvt _ _
    | vfcvt _ _ | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fcmp _ _ _ _ | udiv _ | sdiv _
    | urem _ | srem _ | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _ =>
      simp [SemExt.OpCode.isDoitSafe] at hd

private noncomputable def eNoSt {rs : List Ty} :
    Expr (fun _ => Unit) (fun _ => Unit) rs → Bool :=
  @Expr.rec (fun _ => Unit) (fun _ => Unit) rs (fun _ => Bool) (fun _ _ => Bool)
    (fun op _ ih => SemExt.OpCode.isDoitSafe op.code && ih (Tup.units _)) (fun _ _ ih => ih ())
    (fun _ _ ih => ih ()) (fun _ _ _ ih => ih ()) (fun _ _ _ ih => ih)
    (fun _ _ _ _ _ _ ih => ih (Tup.units _)) (fun _ _ _ _ _ _ _ => false)
    (fun _ _ _ _ _ ih => ih (Tup.units _)) (fun _ _ _ _ _ _ _ => false)
    (fun _ _ _ t e => t && e) (fun _ _ => true) (fun _ => true) (fun _ _ _ => true) true
    (fun _ _ b k => b (Tup.units _) && k (Tup.units _)) true (fun _ _ b s => b (Tup.units _) && s)

private noncomputable def bNoSt {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool :=
  @Blocks.rec (fun _ => Unit) (fun _ => Unit) rs (fun _ => Bool) (fun _ _ => Bool)
    (fun op _ ih => SemExt.OpCode.isDoitSafe op.code && ih (Tup.units _)) (fun _ _ ih => ih ())
    (fun _ _ ih => ih ()) (fun _ _ _ ih => ih ()) (fun _ _ _ ih => ih)
    (fun _ _ _ _ _ _ ih => ih (Tup.units _)) (fun _ _ _ _ _ _ _ => false)
    (fun _ _ _ _ _ ih => ih (Tup.units _)) (fun _ _ _ _ _ _ _ => false)
    (fun _ _ _ t e => t && e) (fun _ _ => true) (fun _ => true) (fun _ _ _ => true) true
    (fun _ _ b k => b (Tup.units _) && k (Tup.units _)) true (fun _ _ b s => b (Tup.units _) && s)

private def hsFns : List Fn := HmacHkdf.bsslHmacHkdfFns ++ Sha384.boringSha384Fns
private theorem hsFns_noSt : hsFns.all (fun f => eNoSt (f.body _ _ (Tup.units _))) = true := by
  t_kernel_rfl

private theorem ctx_zip_eq {α : Type} {f : α → Type} : ∀ {ts : List α} (xs : Tup f ts) {t : α}
    {v₁ v₂ : f t}, ⟨t, v₁, v₂⟩ ∈ Tup.zip xs xs → v₁ = v₂
  | [], (), _, _, _, h => nomatch h
  | _ :: _, (_, xs), _, _, _, h => (List.mem_cons.mp h).elim (fun h1 =>
    by cases h1; rfl) (ctx_zip_eq xs)

private theorem ctx_p {G : Ctx Val Val} (hG : ∀ t v₁ v₂, ⟨t, v₁, v₂⟩ ∈ G → v₁ = v₂)
    {ts : List Ty} (xs : Tup Val ts) : ∀ t v₁ v₂, ⟨t, v₁, v₂⟩ ∈ Tup.zip xs xs ++ G → v₁ = v₂ :=
  fun t v₁ v₂ hm => (List.mem_append.mp hm).elim (ctx_zip_eq xs) (hG t v₁ v₂)

private theorem ar_eq {G : Ctx Val Val} (hG : ∀ t v₁ v₂, ⟨t, v₁, v₂⟩ ∈ G → v₁ = v₂) {t : Ty}
    {a₁ a₂ : Arg Val t} (hr : ArgRel G t a₁ a₂) : a₁.val = a₂.val := by
  cases hr with | var hm => exact hG _ _ _ hm | imm _ => rfl

private theorem tr_eq {G : Ctx Val Val} (hG : ∀ t v₁ v₂, ⟨t, v₁, v₂⟩ ∈ G → v₁ = v₂) :
    ∀ {ts : List Ty} {a₁ a₂ : Tup (Arg Val) ts}, TRel (ArgRel G) a₁ a₂ → vals a₁ = vals a₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h1 h2 => Prod.ext (ar_eq hG h1) (tr_eq hG h2)

private def PETot (Γ : WpEnvG (Unit × LeakTrace)) (allowed : List SigEntry) : Prop :=
  ∀ f as bs, (f, as, bs) ∈ allowed → ∀ xs m tr P E, Γ.call f as bs xs m ((), tr) P E →
    (∀ g cs ys m' w', E g cs ys m' w' → False) →
    ∃ r m' tr', P r m' ((), tr') ∧ List.IsPrefix tr tr'

private def roRdS (ro : RoState) (f : Sym) (as bs : List Ty) : Spec as bs := fun xs m Q _ =>
  ∃ (m_wr m_frame m_read : Mem 64) (tr₀ : LeakTrace) (Q_p : PostG (Unit × LeakTrace) bs),
    (Eq m_wr ⋆ Eq m_frame) m ∧ m_wr.inter m_read = ∅ ∧
    (∀ (k : BitVec 64) (b : UInt8), m_read[k]? = some b → (roLoadMem ro.mem m)[k]? = some b) ∧
    pCryE.call f as bs xs (m_wr.union m_read) ((), tr₀) Q_p (fun _ _ _ _ _ => False) ∧
    (∀ r m' w, Q_p r m' w → ∀ t a, LeakEvent.store t a ∈ w.2 → stDisj m_read t a) ∧
    (∀ r m_wr' w, m_wr'.inter m_read = ∅ → domEq m_wr' m_wr → Q_p r (m_wr'.union m_read) w →
      ∀ m_out, (Eq m_wr' ⋆ Eq m_frame) m_out → Q r m_out)

private def EnvRoR (ro : RoState) (Γ_ro : Env) (allowed : List SigEntry) : Prop :=
  ∀ f as bs, (f, as, bs) ∈ allowed → ∀ xs m Q X, roRdS ro f as bs xs m Q X → Γ_ro f as bs xs m Q X

private abbrev SimPost (ro : RoState) (m_wr₀ m_frame m_read : Mem 64) {rs : List Ty}
    (Q_p : PostG (Unit × LeakTrace) rs) (P_r : Mem 64 → Prop) (m_full : Mem 64)
    (tr : LeakTrace) : Prop :=
  (∃ r mf trf, Q_p r mf ((), trf) ∧ List.IsPrefix tr trf) ∧
  ∀ m_wr, (Eq m_wr ⋆ Eq m_read) m_full → domEq m_wr m_wr₀ → m_wr.inter m_frame = ∅ →
    (∀ (k : BitVec 64) (b : UInt8), m_read[k]? = some b →
      (roLoadMem ro.mem (m_wr.union m_frame))[k]? = some b) → P_r (m_wr.union m_frame)

private def mkTr : (s : List (List Ty)) → Tup Cont s
  | [] => ()
  | _ :: r => ((fun _ _ => True), mkTr r)

private theorem cl_true {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty} {Q : Post rs}
    {X : XPost} : ∀ {sig : List (List Ty)} (bs : Blocks Val Cont rs sig),
    ClosedRoInd ro Γ Ψ Q X bs (mkTr sig)
  | [], .nil => trivial
  | _ :: _, .cons _ bs => ⟨fun _ _ _ => trivial, cl_true bs⟩

private def mkSim (ro : RoState) (m_wr₀ m_frame m_read : Mem 64) {rs : List Ty}
    (Q_p : PostG (Unit × LeakTrace) rs) :
    {s : List (List Ty)} → Tup Cont s → Tup (ContG (Unit × LeakTrace)) s
  | [], () => ()
  | _ :: _, (j, js) =>
    ((fun xs m_full w => SimPost ro m_wr₀ m_frame m_read Q_p (j xs) m_full w.2),
      mkSim ro m_wr₀ m_frame m_read Q_p js)

private abbrev SimD (ro : RoState) (m_wr₀ m_frame m_read : Mem 64) {rs : List Ty}
    (Q_p : PostG (Unit × LeakTrace) rs) (D : Ctx (ContG (Unit × LeakTrace)) Cont) : Prop :=
  ∀ ts j_p j_r, ⟨ts, j_p, j_r⟩ ∈ D → ∀ xs m_full tr,
    j_p xs m_full ((), tr) → SimPost ro m_wr₀ m_frame m_read Q_p (j_r xs) m_full tr

private theorem mz_sim {ro : RoState} {m_wr₀ m_frame m_read : Mem 64} {rs : List Ty}
    {Q_p : PostG (Unit × LeakTrace) rs} :
    ∀ {sig : List (List Ty)} {Js_r : Tup Cont sig},
      SimD ro m_wr₀ m_frame m_read (rs := rs) Q_p (Tup.zip (mkSim ro m_wr₀ m_frame m_read Q_p Js_r)
        Js_r)
  | [], (), _, _, _, h => nomatch h
  | _ :: _, (_, js_r), _, _, _, h => (List.mem_cons.mp h).elim
      (fun h1 => by cases h1; exact fun _ _ _ hj => hj) (mz_sim (Js_r := js_r) _ _ _)

private theorem sp_ext {rs : List Ty} {Q_p : PostG (Unit × LeakTrace) rs} {tr suf : LeakTrace}
    (h : ∃ r mf trf, Q_p r mf ((), trf) ∧ List.IsPrefix (tr ++ suf) trf) :
    ∃ r mf trf, Q_p r mf ((), trf) ∧ List.IsPrefix tr trf :=
  let ⟨r, mf, trf, hQ, hp⟩ := h; ⟨r, mf, trf, hQ, List.IsPrefix.trans ⟨suf, rfl⟩ hp⟩

section ProdToRoM7
variable {ro : RoState} {Γ_ro : Env} {Ψ : CodeSpecEnv} {allowed : List SigEntry}
  {m_wr₀ m_frame m_read : Mem 64} {rs : List Ty} {Q_p : PostG (Unit × LeakTrace) rs}
  {Q_r : Post rs} {X_r : XPost} (ht : PETot pCryE allowed) (hr : EnvRoR ro Γ_ro allowed)
  (hs : ∀ r m' w, Q_p r m' w → ∀ t a, LeakEvent.store t a ∈ w.2 → stDisj m_read t a)
  (hp : ∀ r m_wr w, m_wr.inter m_read = ∅ → domEq m_wr m_wr₀ → m_wr.inter m_frame = ∅ →
    Q_p r (m_wr.union m_read) w → Q_r r (m_wr.union m_frame))
include ht hr hs hp

mutual
  private theorem wf_p2r {G_pr : Ctx Val Val} {D_pr : Ctx (ContG (Unit × LeakTrace)) Cont}
      {G_pu : Ctx Val (fun _ => Unit)} {D_pu : Ctx (ContG (Unit × LeakTrace)) (fun _ => Unit)}
      (hG : ∀ t v₁ v₂, ⟨t, v₁, v₂⟩ ∈ G_pr → v₁ = v₂) (hD : SimD ro m_wr₀ m_frame m_read Q_p D_pr)
      {e_p : Expr Val (ContG (Unit × LeakTrace)) rs} {e_r : Expr Val Cont rs}
      {e_u : Expr (fun _ => Unit) (fun _ => Unit) rs} (hwf_pr : Wf G_pr D_pr e_p e_r)
      (hwf_pu : Wf G_pu D_pu e_p e_u) (hc : e_u.callsOk allowed []) (hns : eNoSt e_u = true) :
      ∀ m_full tr, wpGen ProdS pCryE Q_p (fun _ _ _ _ _ => False) e_p m_full ((), tr) →
        SimPost ro m_wr₀ m_frame m_read Q_p (wpRoInd ro Γ_ro Ψ Q_r X_r e_r) m_full tr := by
    cases hwf_pr with
    | @let_ _ _ _ _ _ k₁ _ hop hk =>
      cases hwf_pu with | let_ hopu hku => cases hop with | mk code hargs =>
      cases hopu with | mk _ _ =>
      simp only [eNoSt, Bool.and_eq_true] at hns
      intro m_full tr h; dsimp only [wpGen, wpRoInd, Op.wp] at h ⊢
      refine ⟨?_, fun m_wr hm hdom hwf hread => ?_⟩
      · have h' : code.wp (vals _) (fun r => ObsSem.ct.onLet code (vals _) tr (fun tr' =>
            wpGen ProdS pCryE Q_p (fun _ _ _ _ _ => False) (k₁ r) m_full ((), tr'))) := h
        obtain ⟨r, tr', h1, hp1⟩ := op_ct_ne code _ tr hns.1 h'
        obtain ⟨res, mf, trf, hQ, hp2⟩ := (wf_p2r (ctx_p hG r) hD (hk r r) (hku r (Tup.units _))
          hc hns.2 m_full tr' h1).1
        exact ⟨res, mf, trf, hQ, List.IsPrefix.trans hp1 hp2⟩
      · rw [← tr_eq hG hargs]; refine OpCode.wp_mono code _ (fun r h1 => ?_) h
        have ⟨tr', htr'⟩ : ∃ tr', wpGen ProdS pCryE Q_p (fun _ _ _ _ _ => False) (k₁ r) m_full
            ((), tr') := by cases code with | prefetch _ => exact ⟨_, h1.2⟩ | _ => exact ⟨tr, h1.2⟩
        exact (wf_p2r (ctx_p hG r) hD (hk r r) (hku r (Tup.units _))
          hc hns.2 m_full tr' htr').2 m_wr hm hdom hwf hread
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ | hlt => exact fun _ _ h => False.elim h.2
    | callTable _ _ _ _ | stackalloc _ _ _ _ => cases hwf_pu; simp [eNoSt] at hns
    | load _ ha hk =>
      cases hwf_pu with | load _ _ hku =>
      intro m_full tr ⟨v, hlv, hk'⟩
      have ih := wf_p2r (fun t v₁ v₂ hm => (List.mem_cons.mp hm).elim
        (fun h1 => by cases h1; rfl) (hG t v₁ v₂)) hD (hk v v) (hku v ()) hc hns m_full _ hk'
      refine ⟨sp_ext ih.1, fun m_wr hm hdom hwf hread => ?_⟩
      obtain ⟨rfl, _⟩ := sepEq.mp hm; rw [ar_eq hG ha] at hlv
      exact ⟨v, lv_mono (u_sub_ro hwf hread) hlv, ih.2 m_wr hm hdom hwf hread⟩
    | store hv ha hk =>
      cases hwf_pu with | store _ _ hku =>
      intro m_full tr ⟨hok_u, hk'⟩; have ih := wf_p2r hG hD hk hku hc hns _ _ hk'
      refine ⟨sp_ext ih.1, fun m_wr hm hdom hwf hread => ?_⟩
      obtain ⟨rfl, hwr⟩ := sepEq.mp hm; obtain ⟨rf, mf, _, hQp, ⟨_, rfl⟩⟩ := ih.1
      have hok_wr := stOkU hok_u (hs rf mf ((), _) hQp _ _ (by simp))
      dsimp only [wpRoInd]; rw [← ar_eq hG ha, ← ar_eq hG hv]
      refine ⟨storeOk_union_of_disjoint hwf hok_wr, ?_⟩
      rw [← storeMem_union_of_disjoint hwf hok_wr]
      exact ih.2 (storeMem m_wr _ _ _) (sepEq.mpr ⟨(storeMem_union_of_disjoint hwr hok_wr).symm,
        storeMem_inter_eq_empty_of_disjoint hwr hok_wr⟩) (fun k => (domEq_storeMem hok_wr k).trans
        (hdom k)) (storeMem_inter_eq_empty_of_disjoint hwf hok_wr)
        (rd_pres (domEq_storeMem hok_wr) hwr hread)
    | @call _ _ f as bs _ args₁ _ _ _ hargs hk =>
      cases hwf_pu with | call _ _ hku =>
      intro m_full tr ⟨P_p, E_p, hcl, hP, hE⟩
      have hcall_noE : pCryE.call f as bs (vals args₁) m_full ((), tr ++ [.call f]) P_p
          (fun _ _ _ _ _ => False) := by
        rcases hcl with ⟨P1, P2, E1, E2, h1, h2, hP12, hE12⟩
        exact ⟨P1, P2, E1, E2, h1, h2, hP12, fun g cs ys m' w1 w2 e1 e2 =>
          hE g cs ys m' (w1, w2) (hE12 g cs ys m' w1 w2 e1 e2)⟩
      refine ⟨?_, fun m_wr hm hdom hwf hread => ?_⟩
      · obtain ⟨r, m1, tr1, hPr, hp1⟩ :=
          ht f as bs hc.1 (vals args₁) m_full _ P_p _ hcall_noE (fun _ _ _ _ _ h => h)
        obtain ⟨res, mf, trf, hQ, hp2⟩ := (wf_p2r (ctx_p hG r) hD (hk r r) (hku r (Tup.units _))
          hc.2 hns m1 tr1 (hP r m1 _ hPr)).1
        exact ⟨res, mf, trf, hQ, List.IsPrefix.trans ⟨_, rfl⟩ (hp1.trans hp2)⟩
      · obtain ⟨rfl, hwr⟩ := sepEq.mp hm
        have hP_st : ∀ r m' w, P_p r m' w → ∀ t a, LeakEvent.store t a ∈ w.2 → stDisj m_read t a :=
          fun r m' ⟨⟨⟩, tr1⟩ hPr t a hmem => by
            obtain ⟨rf, mf, _, hQp, ⟨suf, rfl⟩⟩ := (wf_p2r (ctx_p hG r) hD (hk r r)
              (hku r (Tup.units _)) hc.2 hns m' tr1 (hP r m' _ hPr)).1
            exact hs rf mf ((), tr1 ++ suf) hQp t a (List.mem_append_left suf hmem)
        let P_r : Post _ := fun r m_out => ∃ m_wr' w, m_wr'.inter m_read = ∅ ∧ domEq m_wr' m_wr ∧
          P_p r (m_wr'.union m_read) w ∧ (Eq m_wr' ⋆ Eq m_frame) m_out
        dsimp only [wpRoInd]; rw [← tr_eq hG hargs]
        refine ⟨P_r, (fun _ _ _ _ => False), hr f _ _ hc.1 _ (m_wr.union m_frame) P_r
          (fun _ _ _ _ => False) ⟨m_wr, m_frame, m_read, tr ++ [.call f], P_p, sepEq.mpr ⟨rfl, hwf⟩,
          hwr, hread, hcall_noE, hP_st, fun _ _ _ h1 h2 h3 _ h4 => ⟨_, _, h1, h2, h3, h4⟩⟩,
          ?_, fun _ _ _ _ h => False.elim h⟩
        rintro r m_out ⟨m_wr', ⟨⟨⟩, tr1⟩, hwr', hd', hPr, hm_out⟩
        obtain ⟨rfl, hwf'⟩ := sepEq.mp hm_out
        exact (wf_p2r (ctx_p hG r) hD (hk r r) (hku r (Tup.units _)) hc.2 hns _ tr1
          (hP r _ _ hPr)).2 m_wr' (sepEq.mpr ⟨rfl, hwr'⟩) (fun k => (hd' k).trans (hdom k)) hwf'
          (rd_pres hd' hwr hread)
    | @jnz _ _ c₁ _ _ _ _ _ hcd ht1 he1 =>
      cases hwf_pu with | jnz _ htu heu =>
      simp only [eNoSt, Bool.and_eq_true] at hns; intro m_full tr ⟨hT, hF⟩; cases hcv : c₁.val with
      | true =>
        have ih := wf_p2r hG hD ht1 htu hc.1 hns.1 m_full _ (hT hcv)
        exact ⟨sp_ext ih.1, fun m_wr hm hdom hwf hread => by
          dsimp only [wpRoInd]; rw [← ar_eq hG hcd, hcv]
          exact ⟨fun _ => ih.2 m_wr hm hdom hwf hread, Bool.noConfusion⟩⟩
      | false =>
        have ih := wf_p2r hG hD he1 heu hc.2 hns.2 m_full _ (hF hcv)
        exact ⟨sp_ext ih.1, fun m_wr hm hdom hwf hread => by
          dsimp only [wpRoInd]; rw [← ar_eq hG hcd, hcv]
          exact ⟨Bool.noConfusion, fun _ => ih.2 m_wr hm hdom hwf hread⟩⟩
    | jump hmem hargs =>
      intro m_full tr h; dsimp only [wpGen, wpRoInd] at h ⊢; rw [← tr_eq hG hargs]
      exact hD _ _ _ hmem _ m_full tr h
    | ret hargs =>
      intro m_full tr h; dsimp only [wpGen, wpRoInd] at h ⊢; rw [← tr_eq hG hargs]
      exact ⟨⟨_, m_full, tr, h, List.prefix_refl tr⟩, fun m_wr hm hdom hwf _ => by
        obtain ⟨rfl, hwr⟩ := sepEq.mp hm; exact hp _ m_wr ((), tr) hwr hdom hwf h⟩
    | exit _ _ => exact fun _ _ h => False.elim h
    | @group _ _ _ _ b₂ _ k₂ hb hk =>
      cases hwf_pu with | group hbu hku =>
      simp only [eNoSt, Bool.and_eq_true] at hns; intro m_full tr h
      have step : ∀ Js_r, ClosedRoInd ro Γ_ro Ψ Q_r X_r (b₂ Js_r) Js_r → SimPost ro m_wr₀ m_frame
          m_read Q_p (wpRoInd ro Γ_ro Ψ Q_r X_r (k₂ Js_r)) m_full tr := fun Js_r hcl_r => by
        let Js_p := mkSim ro m_wr₀ m_frame m_read Q_p Js_r
        have hD' :
          SimD ro m_wr₀ m_frame m_read Q_p (Tup.zip Js_p Js_r ++ D_pr) := fun ts jp jr hm =>
          (List.mem_append.mp hm).elim (mz_sim ts jp jr) (hD ts jp jr)
        exact wf_p2r hG hD' (hk Js_p Js_r) (hku Js_p (Tup.units _)) hc.2 hns.2 m_full tr
          (h Js_p (wfB_p2r hG hD' (hb Js_p Js_r) (hbu Js_p (Tup.units _)) hc.1 hns.1 Js_r hcl_r))
      have htriv := cl_true (ro := ro) (Γ := Γ_ro) (Ψ := Ψ) (Q := Q_r) (X := X_r) (b₂ (mkTr _))
      exact ⟨(step _ htriv).1, fun m_wr hm hdom hwf hread Js_r hcl_r =>
        (step Js_r hcl_r).2 m_wr hm hdom hwf hread⟩

  private theorem wfB_p2r {G_pr : Ctx Val Val} {D_pr : Ctx (ContG (Unit × LeakTrace)) Cont}
      {G_pu : Ctx Val (fun _ => Unit)} {D_pu : Ctx (ContG (Unit × LeakTrace)) (fun _ => Unit)}
      {sig : List (List Ty)} (hG : ∀ t v₁ v₂, ⟨t, v₁, v₂⟩ ∈ G_pr → v₁ = v₂)
      (hD : SimD ro m_wr₀ m_frame m_read Q_p D_pr) {bs_p : Blocks Val (ContG (Unit × LeakTrace)) rs
      sig} {bs_r : Blocks Val Cont rs sig} {bs_u : Blocks (fun _ => Unit) (fun _ => Unit) rs sig}
      (hwf_pr : WfB G_pr D_pr bs_p bs_r) (hwf_pu : WfB G_pu D_pu bs_p bs_u)
      (hc : bs_u.callsOk allowed []) (hns : bNoSt bs_u = true) (Js_r : Tup Cont sig)
      (hcl_r : ClosedRoInd ro Γ_ro Ψ Q_r X_r bs_r Js_r) :
      ClosedG ProdS pCryE Q_p (fun _ _ _ _ _ => False) bs_p
        (mkSim ro m_wr₀ m_frame m_read Q_p Js_r) := by
    have _ : _ ∧ _ ∧ _ ∧ _ := ⟨ht, hr, hs, hp⟩; cases hwf_pr with
    | nil => trivial
    | cons hbh hbs =>
      cases hwf_pu with | cons hbhu hbsu =>
      simp only [bNoSt, Bool.and_eq_true] at hns
      exact ⟨fun xs m_full ⟨⟨⟩, tr⟩ hb =>
        (let ih := wf_p2r (ctx_p hG xs) hD (hbh xs xs) (hbhu xs (Tup.units _)) hc.1 hns.1 m_full tr
          hb; ⟨ih.1, fun m_wr hm hdom hwf hread => hcl_r.1 xs _ (ih.2 m_wr hm hdom hwf hread)⟩),
        wfB_p2r hG hD hbs hbsu hc.2 hns.2 Js_r.2 hcl_r.2⟩
end
end ProdToRoM7

private theorem d_hm {fn : Fn} (hmem : fn ∈ HmacHkdf.bsslHmacHkdfFns) :
    bsslCryptoBaseEnv fn.name fn.as fn.rs = HmacHkdf.bsslHmacHkdfEnv fn.name fn.as fn.rs ∧
    bsslCryptoBaseCtEnv.call fn.name fn.as fn.rs =
      HmacHkdf.bsslHmacHkdfCtEnv.call fn.name fn.as fn.rs :=
  have hm : fn.name ∈ bsslHmacNames := List.mem_map_of_mem hmem
  ⟨ite_eq_left hm, funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    ite_eq_left hm⟩

private theorem d_s3 {fn : Fn} (hmem : fn ∈ Sha384.boringSha384Fns) :
    bsslCryptoBaseEnv fn.name fn.as fn.rs = Sha384.boringSha384Env fn.name fn.as fn.rs ∧
    bsslCryptoBaseCtEnv.call fn.name fn.as fn.rs =
      Sha384.boringSha384CtEnv.call fn.name fn.as fn.rs := by
  have hnd12 : (bsslHmacNames ++ bsslSha384Names).Nodup := listNodup_nodup (by t_kernel_rfl)
  have hnot1 : fn.name ∉ bsslHmacNames := fun hm =>
    (List.nodup_append.mp hnd12).2.2 fn.name hm fn.name (List.mem_map_of_mem hmem) rfl
  have hm2 : fn.name ∈ bsslSha384Names := List.mem_map_of_mem hmem
  exact ⟨by dsimp only [bsslCryptoBaseEnv, bsslDispatch8]; rw [ite_eq_right hnot1, ite_eq_left hm2],
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => by
      dsimp only [bsslCryptoBaseCtEnv, bsslDispatch8]; rw [ite_eq_right hnot1, ite_eq_left hm2]⟩

private theorem hs_pwp {fn : Fn} (hmem : fn ∈ hsFns) {xs : Tup Val fn.as} {m : Mem 64}
    {tr : LeakTrace} {Q_p : PostG (Unit × LeakTrace) fn.rs} {X_p : XPostG (Unit × LeakTrace)}
    (hcl : pCryE.call fn.name fn.as fn.rs xs m ((), tr) Q_p X_p) :
    fn.body.wpGen ProdS pCryE xs m ((), tr) Q_p X_p := by
  have hmemBase : fn ∈ bsslCryptoBaseFns := by
    simp only [hsFns, bsslCryptoBaseFns, List.mem_append] at hmem ⊢
    rcases hmem with h | h <;> simp [h]
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem (List.mem_append_left bsslC0ppFns hmemBase)
  obtain ⟨hwf, _, _⟩ := bsslTls13FullMod_calls_ro_wf_ok pre fn post hsp
  rcases hcl with ⟨P1, P2, E1, E2, h1, h2, hP, hE⟩
  have liftW : ∀ {Γ₀ : Env} {fs : List Fn},
      (∀ p q, fs = p ++ fn :: q → fn.Wf ∧ fn.callsOk (p.map Fn.sig ++ []) [] ∧
        ∀ xs m P E, Γ₀ fn.name fn.as fn.rs xs m P E → Func.wp Γ₀ fn.body xs m P E) →
      fn ∈ fs → (∀ q ∈ fs, bsslCryptoBaseEnv q.name q.as q.rs = Γ₀ q.name q.as q.rs) →
      Func.wp bsslCryptoBaseEnv fn.body xs m (PostG.toPlain P1) (XPostG.toPlain E1) :=
    fun hokM hmf hd => by
      obtain ⟨p, q, hsp1⟩ := List.append_of_mem hmf; have hok := hokM p q hsp1
      change bsslCryptoBaseEnv fn.name fn.as fn.rs xs m _ _ at h1; rw [hd fn hmf] at h1
      refine wp_env_agree_of_callsOk (hok.1 Val _ Cont _ xs (Tup.units fn.as)) hok.2.1
        (fun g as bs hsig ys m' P E hG => by
          simp only [List.append_nil] at hsig; obtain ⟨q', hq', hqs⟩ := List.mem_map.mp hsig
          cases hqs; rw [hd q' (hsp1 ▸ List.mem_append_left _ hq')]; exact hG) m
        (hok.2.2 xs m _ _ h1)
  have liftC : ∀ {Γ₀ : WpEnvG LeakTrace} {fs : List Fn},
      (∀ p q, fs = p ++ fn :: q → fn.Wf ∧ fn.callsOk (p.map Fn.sig ++ []) [] ∧
        ∀ xs m tr P E, Γ₀.call fn.name fn.as fn.rs xs m tr P E →
          Func.wpGen ObsSem.ct Γ₀ fn.body xs m tr P E) →
      fn ∈ fs → (∀ q ∈ fs, bsslCryptoBaseCtEnv.call q.name q.as q.rs = Γ₀.call q.name q.as q.rs) →
      Func.wpGen ObsSem.ct bsslCryptoBaseCtEnv fn.body xs m tr P2 E2 := fun hokM hmf hd => by
    obtain ⟨p, q, hsp1⟩ := List.append_of_mem hmf; have hok := hokM p q hsp1; rw [hd fn hmf] at h2
    refine wpGen_env_agree_of_callsOk ObsSem.ct_mono (hok.1 Val _ _ _ xs (Tup.units fn.as)) hok.2.1
      (fun g as bs hsig ys m' tr' P E hG => by
        simp only [List.append_nil] at hsig; obtain ⟨q', hq', hqs⟩ := List.mem_map.mp hsig
        cases hqs; rw [hd q' (hsp1 ▸ List.mem_append_left _ hq')]; exact hG) m tr
      (hok.2.2 xs m tr P2 E2 h2)
  exact wpGen_mono (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono) pCryE
    (fun r m' ⟨⟨⟩, tr'⟩ ⟨h1', h2'⟩ => hP r m' () tr' h1' h2')
    (fun g cs ys m' ⟨⟨⟩, tr'⟩ ⟨e1', e2'⟩ => hE g cs ys m' () tr' e1' e2') (fn.body Val _ xs) m
    ((), tr) (Func.wp_and_ct_conj hwf
      ((List.mem_append.mp hmem).elim
        (fun h => liftW (fun p q hs => HmacHkdf.bsslHmacHkdfMod_ok.fnsOk p fn q hs) h
          (fun _ hq => (d_hm hq).1))
        (fun h => liftW (fun p q hs => Sha384.boringSha384Mod_ok.fnsOk p fn q hs) h
          (fun _ hq => (d_s3 hq).1)))
      ((List.mem_append.mp hmem).elim
        (fun h => liftC (fun p q hs => HmacHkdf.bsslHmacHkdfMod_ct_ok.fnsOk p fn q hs) h
          (fun _ hq => (d_hm hq).2))
        (fun h => liftC (fun p q hs => Sha384.boringSha384Mod_ct_ok.fnsOk p fn q hs) h
          (fun _ hq => (d_s3 hq).2))))

private theorem hs_roTot (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    ∀ i (hi : i < hsFns.length),
      let fn := hsFns[i]'hi
      (∀ xs m tr P E, pCryE.call fn.name fn.as fn.rs xs m ((), tr) P E →
        (∀ g cs ys m' w', E g cs ys m' w' → False) →
        ∃ r m' tr', P r m' ((), tr') ∧ List.IsPrefix tr tr') ∧
      (M7E Ψ ro).Has fn.name (roRdS ro fn.name fn.as fn.rs) := by
  intro i; induction i using Nat.strongRecOn with | ind i ih =>
    intro hi; let fn := hsFns[i]'hi; have hmem : fn ∈ hsFns := List.getElem_mem hi
    have hspSub : hsFns = hsFns.take i ++ fn :: hsFns.drop (i + 1) := by
      have h1 := (List.take_append_drop i hsFns).symm; rwa [List.drop_eq_getElem_cons hi] at h1
    have hspM7 : bsslTls13M7Mod.fns = hsFns.take i ++ fn :: (hsFns.drop (i + 1) ++
      AesGcm.aesGcmBsslFns ++ ChaChaPoly.chaChaPolyBsslFns ++ X25519.x25519BsslFns ++
      bsslSha512ExtraFns ++ bsslEd25519ExtraFns ++ FiatCrypto.P256Ecc.p256BsslFns ++
      FiatCrypto.P384Ecc.p384BsslFns ++ bsslM7C0ppFns) := by
      have h0 : bsslTls13M7Mod.fns = hsFns ++ AesGcm.aesGcmBsslFns ++
        ChaChaPoly.chaChaPolyBsslFns ++ X25519.x25519BsslFns ++ bsslSha512ExtraFns ++
        bsslEd25519ExtraFns ++ FiatCrypto.P256Ecc.p256BsslFns ++
        FiatCrypto.P384Ecc.p384BsslFns ++ bsslM7C0ppFns := by
        simp only [bsslTls13M7Mod, bsslTls13M7Fns, bsslM7CryptoBaseFns, bsslCryptoBaseFns,
          hsFns, List.append_assoc]
      rw [h0]; (conv => lhs; rw [hspSub]); simp only [List.append_assoc, List.cons_append]
    have hmemM7 : fn ∈ bsslTls13M7Fns := by
      change fn ∈ bsslTls13M7Mod.fns; rw [hspM7]
      simp only [List.mem_append, List.mem_cons, true_or, or_true]
    obtain ⟨hwf, hc, _⟩ := bsslTls13M7Mod_calls_ro_wf_ok _ fn _ hspM7
    have hns : eNoSt (fn.body _ _ (Tup.units _)) = true := List.all_eq_true.mp hsFns_noSt fn hmem
    have hma : ∀ f as bs, (f, as, bs) ∈ (hsFns.take i).map Fn.sig → ∃ j, ∃ (hj : j < i),
      (hsFns[j]'(Nat.lt_trans hj hi)).name = f ∧ (hsFns[j]'(Nat.lt_trans hj hi)).as = as ∧
      (hsFns[j]'(Nat.lt_trans hj hi)).rs = bs := fun f as bs hsig => by
      obtain ⟨q, hq, hqsig⟩ := List.mem_map.mp hsig
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      have hji : j < i := by rw [List.length_take] at hj; omega
      have hqeq : (hsFns.take i)[j]'hj = hsFns[j]'(Nat.lt_trans hji hi) := List.getElem_take
      rw [hqeq] at hqsig; cases hqsig; exact ⟨j, hji, rfl, rfl, rfl⟩
    have htot : PETot pCryE _ := fun f as bs hsig xs m tr P E hcl hEn => by
      obtain ⟨j, hji, rfl, rfl, rfl⟩ := hma f as bs hsig; exact (ih j hji _).1 xs m tr P E hcl hEn
    have hroG : EnvRoR ro (M7E Ψ ro) _ := fun f as bs hsig xs m Q X hS => by
      obtain ⟨j, hji, rfl, rfl, rfl⟩ := hma f as bs hsig; exact (ih j hji _).2 xs m Q X hS
    refine ⟨fun xs m tr P E hcl hEn => (wf_p2r (ro := ro) (Γ_ro := M7E Ψ ro) (Ψ := Ψ ro)
        (m_wr₀ := ∅) (m_frame := ∅) (m_read := ∅) (Q_p := P) (Q_r := fun _ _ => True)
        (X_r := fun _ _ _ _ => True) htot hroG (fun _ _ _ _ _ _ _ _ _ hm => by
          rw [mem_iff_isSome_getElem?, getElem?_empty] at hm; cases hm)
        (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ hm => ctx_zip_eq xs hm)
        (fun _ _ _ h => absurd h List.not_mem_nil) (hwf Val Val _ Cont xs xs)
        (hwf Val _ _ _ xs (Tup.units _)) hc hns m tr
        (wpGen_mono (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono) pCryE (fun _ _ _ h => h)
          (fun g cs ys m' w' he => hEn g cs ys m' w' he) _ m ((), tr) (hs_pwp hmem hcl))).1,
      bsslTls13M7Env_has_of_wp hmemM7 fun xs m Q X hsp => ?_⟩
    rcases hsp with ⟨m_wr, m_frame, m_read, tr₀, Q_p, hm, hwr, hread, hcl, hstores, hPost⟩
    obtain ⟨rfl, hwf_m⟩ := sepEq.mp hm
    exact (wf_p2r (Ψ := Ψ ro) (m_wr₀ := m_wr) (m_frame := m_frame) (X_r := X) htot hroG hstores
      (fun r m_wr' w hwr' hdom' hwf' hQp =>
        hPost r m_wr' w hwr' hdom' hQp _ (sepEq.mpr ⟨rfl, hwf'⟩))
      (fun _ _ _ hm => ctx_zip_eq xs hm) (fun _ _ _ h => absurd h List.not_mem_nil)
      (hwf Val Val _ Cont xs xs) (hwf Val _ _ _ xs (Tup.units _)) hc hns (m_wr.union m_read) tr₀
      (hs_pwp hmem hcl)).2 m_wr (sepEq.mpr ⟨rfl, hwr⟩) (fun _ => Iff.rfl) hwf_m hread

private theorem m7_roRead (Ψ : RoState → CodeSpecEnv) (ro : RoState) {fn : Fn} (hmem : fn ∈ hsFns) :
    (M7E Ψ ro).Has fn.name (roRdS ro fn.name fn.as fn.rs) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem; exact (hs_roTot Ψ ro i hi).2

private def RegIn (m : Mem 64) (p : BitVec 64) (n : Nat) : Prop := ∀ j < n, p + bv64 j ∈ m
private def TSIn (m : Mem 64) (tr : LeakTrace) : Prop :=
  ∀ t a, LeakEvent.store t a ∈ tr → ∀ i < t.bytes, a + bv64 i ∈ m

private theorem ts_to_disj {m_wr m_read : Mem 64} {tr : LeakTrace} (hd : m_wr.inter m_read = ∅)
    (h : TSIn m_wr tr) : ∀ t a, LeakEvent.store t a ∈ tr → stDisj m_read t a :=
  fun t a hm i hi => nmem_ie hd (h t a hm i hi)

private theorem regIn_sep {m : Mem 64} {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    (hm : (region p n ⋆ R) m) : RegIn m p n := fun j hj => by
  rcases sep_iff.mp hm with ⟨_, _, rfl, _, ⟨_, hbl, rfl⟩, _⟩
  rw [union_eq, mem_union_iff]; left; rw [mem_At_iff]; exact ⟨j, by omega, rfl⟩

private theorem regIn_sub {m : Mem 64} {p : BitVec 64} {off k n : Nat} (h : RegIn m p n)
    (hle : off + k ≤ n) : RegIn m (p + bv64 off) k := fun j hj => by
  rw [show p + bv64 off + bv64 j = p + bv64 (off + j) by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]]
  exact h (off + j) (by omega)

private theorem ts_app {m : Mem 64} {xs ys : LeakTrace} :
    TSIn m (xs ++ ys) ↔ TSIn m xs ∧ TSIn m ys :=
  ⟨fun h => ⟨fun t a hm => h t a (List.mem_append_left _ hm),
             fun t a hm => h t a (List.mem_append_right _ hm)⟩,
   fun ⟨hx, hy⟩ t a hm => (List.mem_append.mp hm).elim (hx t a) (hy t a)⟩

private theorem ts_nil (m : Mem 64) : TSIn m [] ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ h => nomatch h⟩

private theorem ts_cons {m : Mem 64} {ev : LeakEvent} {rest : LeakTrace} :
    TSIn m (ev :: rest) ↔
      (∀ t a, ev = .store t a → ∀ i < t.bytes, a + bv64 i ∈ m) ∧ TSIn m rest :=
  ⟨fun h => ⟨fun t a e => h t a (e ▸ List.mem_cons_self),
             fun t a hm => h t a (List.mem_cons_of_mem _ hm)⟩,
   fun ⟨h1, h2⟩ t a hm => (List.mem_cons.mp hm).elim (fun e => h1 t a e.symm) (h2 t a)⟩

private theorem ts_at {m : Mem 64} {p : BitVec 64} {n off : Nat} {t : Ty} (h : RegIn m p n)
    (hle : off + t.bytes ≤ n) : ∀ i < t.bytes, (p + bv64 off) + bv64 i ∈ m := regIn_sub h hle

private theorem ts_i8 {m : Mem 64} {p : BitVec 64} {n off : Nat} (h : RegIn m p n) (ho : off < n) :
    ∀ i < (i8 : Ty).bytes, (p + bv64 off) + bv64 i ∈ m :=
  ts_at (t := i8) h (off := off) (by show off + 1 ≤ n; omega)

private theorem ts_w {m : Mem 64} {p : BitVec 64} {n off : Nat} {t : Ty} (h : RegIn m p n)
    (ho : off + t.bytes ≤ n) : ∀ i < t.bytes, (p + bv64 off) + bv64 i ∈ m := ts_at h ho

local macro "ts_simp" : tactic =>
  `(tactic| simp only [ts_app, ts_cons, ts_nil, LeakEvent.store.injEq, reduceCtorEq, false_implies,
    implies_true, true_and, and_true, and_assoc])

private theorem ts_iter {m : Mem 64} {start count : Nat} {f : Nat → LeakTrace}
    (hf : ∀ i < count, TSIn m (f (start + i))) : TSIn m (iterLeak start count f) := by
  induction count generalizing start with
  | zero => exact (ts_nil m).mpr trivial
  | succ k ih => exact ts_app.mpr ⟨by simpa using hf 0 (Nat.zero_lt_succ k), ih fun i hi => by
      rw [show start + 1 + i = start + (i + 1) by omega]; exact hf (i + 1) (Nat.succ_lt_succ hi)⟩

private theorem ts_dw {m : Mem 64} {start count : Nat} {f : Nat → LeakTrace}
    (hf : ∀ i < count, TSIn m (f (start + i))) : TSIn m (doWhileLeak start count f) :=
  ts_iter fun i hi => by ts_simp; exact hf i hi

private theorem ts_for {m : Mem 64} {n : Nat} {f : Nat → LeakTrace}
    (hf : ∀ i < n, TSIn m (f i)) : TSIn m (forLeak n f) := by
  dsimp only [forLeak]; ts_simp; exact ts_iter fun i hi => by ts_simp; simpa using hf i hi

private theorem ts_loads {m : Mem 64} {t : Ty} {ps : List (BitVec 64)} :
    TSIn m (ps.map (.load t)) :=
  fun _ _ hm => by simp only [List.mem_map] at hm; rcases hm with ⟨_, _, h⟩; cases h

private theorem ts_st8_32 {m : Mem 64} {st : BitVec 64} (h : RegIn m st 32) :
    TSIn m (HmacHkdf.stores8_32 st) := fun _ _ hm i hi => by
  simp only [HmacHkdf.stores8_32, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨_, hp, heq⟩; cases heq; have : (i32 : Ty).bytes = 4 := rfl
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h i (by omega)
  all_goals exact ts_at (t := i32) h (by decide) i hi

private theorem ts_st8_64 {m : Mem 64} {st : BitVec 64} (h : RegIn m st 64) :
    TSIn m (Sha384.stores8 st) := fun _ _ hm i hi => by
  simp only [Sha384.stores8, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨_, hp, heq⟩; cases heq; have : (i64 : Ty).bytes = 8 := rfl
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h i (by omega)
  all_goals exact ts_at (t := i64) h (by decide) i hi

private theorem ts_mz {m : Mem 64} {buf len : BitVec 64} {n : Nat} (h : RegIn m buf n)
    (hle : len.toNat ≤ n) : TSIn m (HmacHkdf.hmacMemzeroLeak buf len) := by
  dsimp only [HmacHkdf.hmacMemzeroLeak]; split
  · ts_simp
  · ts_simp; exact ts_dw fun i hi => by
      ts_simp; rintro _ _ ⟨rfl, rfl⟩; simpa using ts_i8 h (by omega)

private theorem ts_cp {m : Mem 64} {dst src len : BitVec 64} {n : Nat} (h : RegIn m dst n)
    (hle : len.toNat ≤ n) : TSIn m (HmacHkdf.hmacCopyBytesLeak dst src len) := by
  dsimp only [HmacHkdf.hmacCopyBytesLeak]; split
  · ts_simp
  · ts_simp; exact ts_dw fun i hi => by
      ts_simp; rintro _ _ ⟨rfl, rfl⟩; simpa using ts_i8 h (by omega)

private theorem ts_c256 {m : Mem 64} {st blk kptr wptr : BitVec 64} (hst : RegIn m st 32)
    (hw : RegIn m wptr 64) : TSIn m (HmacHkdf.sha256CompressWLeak st blk kptr wptr) := by
  dsimp only [HmacHkdf.sha256CompressWLeak, HmacHkdf.loads8_32]
  simp only [ts_app, ts_loads, ts_st8_32 hst, true_and, and_true]
  refine ⟨ts_dw fun i hi => by
      ts_simp; rintro _ _ ⟨rfl, rfl⟩
      simpa using ts_w (t := i32) hw (by show 4 * i + 4 ≤ 64; omega),
    ts_dw fun i hi => by
      ts_simp; rintro _ _ ⟨rfl, rfl⟩; have : (16 + i) % 16 < 16 := Nat.mod_lt _ (by decide)
      exact ts_w (t := i32) hw (by show 4 * ((16 + i) % 16) + 4 ≤ 64; omega)⟩

private theorem ts_u256 {m : Mem 64} {ctx total data len kptr : BitVec 64}
    (hctx : RegIn m ctx 160) :
    TSIn m (HmacHkdf.sha256CtxUpdateLeak ctx total data len kptr) := by
  have hst : RegIn m ctx 32 := fun j hj => hctx j (by omega)
  have hbuf := regIn_sub hctx (off := 32) (k := 64) (by omega)
  have hw := regIn_sub hctx (off := 96) (k := 64) (by omega)
  have halign : ∀ d l, TSIn m (HmacHkdf.sha256CtxUpdateAlignedLeak ctx d l kptr) := fun d l => by
    dsimp only [HmacHkdf.sha256CtxUpdateAlignedLeak]
    have hrem : (l &&& 63#64).toNat ≤ 64 := by
      rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 63 from rfl]
      exact Nat.le_trans Nat.and_le_right (by decide)
    ts_simp; refine ⟨?_, ts_cp hbuf hrem⟩; dsimp only [HmacHkdf.sha256CompressBlocksLeak]
    split
    · ts_simp
    · ts_simp; exact ts_dw fun _ _ => by ts_simp; exact ts_c256 hst hw
  dsimp only [HmacHkdf.sha256CtxUpdateLeak]
  have hbl : (total &&& 63#64).toNat ≤ 63 := by
    rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 63 from rfl]; exact Nat.and_le_right
  have hnd : (64#64 - (total &&& 63#64)).toNat = 64 - (total &&& 63#64).toNat := by
    rw [BitVec.toNat_sub_of_le (by show (total &&& 63#64).toNat ≤ 64; omega)]; rfl
  have hsub : RegIn m ((ctx + 32#64) + (total &&& 63#64)) (64 - (total &&& 63#64).toNat) := by
    have h1 := regIn_sub hbuf (off := (total &&& 63#64).toNat) (k := 64 - (total &&& 63#64).toNat)
      (by omega); rwa [show bv64 (total &&& 63#64).toNat = total &&& 63#64 by simp [bv64]] at h1
  split
  · ts_simp; exact halign data len
  · split
    · ts_simp; exact ⟨ts_cp hsub (by omega), ts_c256 hst hw, halign _ _⟩
    · next _ hule =>
      have : len.toNat < (64#64 - (total &&& 63#64)).toNat := by
        simp only [BitVec.ule, decide_eq_true_eq, not_le] at hule; exact hule
      ts_simp; exact ts_cp hsub (by omega)

private theorem ts_nk256 {m : Mem 64} {kblk key klen kptr ctx : BitVec 64}
    (hkblk : RegIn m kblk 64) (hctx : RegIn m ctx 160) :
    TSIn m (HmacHkdf.hmacNormKeyLeak kblk key klen kptr ctx) := by
  dsimp only [HmacHkdf.hmacNormKeyLeak]
  refine ts_app.mpr ⟨by ts_simp; exact ts_mz hkblk (by decide), ?_⟩; split
  · dsimp only [HmacHkdf.sha256HashKLeak, HmacHkdf.sha256InitIvLeak]; ts_simp
    have hst : RegIn m ctx 32 := fun j hj => hctx j (by omega)
    have hbuf := regIn_sub hctx (off := 32) (k := 64) (by omega)
    have hw := regIn_sub hctx (off := 96) (k := 64) (by omega)
    refine ⟨ts_st8_32 hst, ts_u256 hctx, ?_⟩
    have hsb : TSIn m (HmacHkdf.sha256StoreBeLeak kblk ctx) := ts_iter fun i hi => by
      ts_simp; rintro _ _ ⟨rfl, rfl⟩; simpa using ts_w (n := 32) (t := i32) (fun j hj => hkblk j
        (by omega)) (by show 4 * i + 4 ≤ 32; omega)
    have hbl : (klen &&& 63#64).toNat ≤ 63 := by
      rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 63 from rfl]; exact Nat.and_le_right
    have hp80 : ∀ i < (i8 : Ty).bytes, ctx + 32#64 + (klen &&& 63#64) + bv64 i ∈ m := by
      have h1 := ts_i8 hbuf (off := (klen &&& 63#64).toNat) (by omega)
      rwa [show bv64 (klen &&& 63#64).toNat = klen &&& 63#64 by simp [bv64]] at h1
    have hb56 := ts_at (t := i64) hbuf (off := 56) (by decide)
    have hzp : ∀ lim : Nat, (klen &&& 63#64).toNat ≤ lim → lim < 64 → RegIn m (ctx + 32#64 + (klen
        &&& 63#64) + 1#64) (lim - (klen &&& 63#64).toNat) := fun lim _ _ => by
      rw [show ctx + 32#64 + (klen &&& 63#64) + 1#64 = ctx + 32#64 + bv64 ((klen &&& 63#64).toNat +
        1) by rw [BitVec.add_assoc]; congr 1]; exact regIn_sub hbuf (by omega)
    dsimp only [HmacHkdf.sha256CtxFinalLeak]; split
    · next hlt =>
      have : (klen &&& 63#64).toNat < 56 := by simpa [BitVec.ult] using hlt
      have hz : (55#64 - (klen &&& 63#64)).toNat ≤ 55 - (klen &&& 63#64).toNat := by
        rw [BitVec.toNat_sub_of_le (by show (klen &&& 63#64).toNat ≤ 55; omega)]
        exact Nat.le_refl _
      ts_simp; exact ⟨fun _ _ ⟨a, b⟩ => a ▸ b ▸ hp80, ts_mz (hzp 55 (by omega) (by decide)) hz,
        fun _ _ ⟨a, b⟩ => a ▸ b ▸ hb56, ts_c256 hst hw, hsb⟩
    · have hz : (63#64 - (klen &&& 63#64)).toNat ≤ 63 - (klen &&& 63#64).toNat := by
        rw [BitVec.toNat_sub_of_le (by show (klen &&& 63#64).toNat ≤ 63; omega)]
        exact Nat.le_refl _
      ts_simp; exact ⟨fun _ _ ⟨a, b⟩ => a ▸ b ▸ hp80, ts_mz (hzp 63 hbl (by decide)) hz,
        ts_c256 hst hw, ts_mz hbuf (by decide), fun _ _ ⟨a, b⟩ => a ▸ b ▸ hb56, ts_c256 hst hw, hsb⟩
  · next hle =>
    have : klen.toNat ≤ 64 := by simp only [BitVec.ult, decide_eq_true_eq, not_lt] at hle; exact hle
    ts_simp; exact ts_cp hkblk this

private theorem ts_c512 {m : Mem 64} {st blk kptr wptr : BitVec 64} (hst : RegIn m st 64)
    (hw : RegIn m wptr 128) : TSIn m (Sha384.sha512CompressWLeak st blk kptr wptr) := by
  dsimp only [Sha384.sha512CompressWLeak, Sha384.loads8]
  simp only [ts_app, ts_loads, ts_st8_64 hst, true_and, and_true]
  refine ⟨ts_dw fun i hi => by
      ts_simp; rintro _ _ ⟨rfl, rfl⟩
      simpa using ts_w (t := i64) hw (by show 8 * i + 8 ≤ 128; omega),
    ts_dw fun i hi => by
      ts_simp; rintro _ _ ⟨rfl, rfl⟩; have : (16 + i) % 16 < 16 := Nat.mod_lt _ (by decide)
      exact ts_w (t := i64) hw (by show 8 * ((16 + i) % 16) + 8 ≤ 128; omega)⟩

private theorem ts_ft512 {m : Mem 64} {st tail len kptr wk : BitVec 64} (hst : RegIn m st 64)
    (hw : RegIn m wk 256) (hlt : len.toNat < 128) :
    TSIn m (Sha384.sha512FinalizeTailLeak st tail len kptr wk) := by
  have hw0 : RegIn m wk 128 := fun j hj => hw j (by omega)
  have hblk := regIn_sub hw (off := 128) (k := 128) (by omega)
  have h112 := ts_at (t := i64) hblk (off := 112) (by decide)
  have h120 := ts_at (t := i64) hblk (off := 120) (by decide)
  dsimp only [Sha384.sha512FinalizeTailLeak]; ts_simp
  refine ⟨ts_for fun i hi => by
      ts_simp; rintro _ _ ⟨rfl, rfl⟩; exact ts_w (t := i64) hblk (by show 8 * i + 8 ≤ 128; omega),
    ts_for fun i hi => by ts_simp; rintro _ _ ⟨rfl, rfl⟩; exact ts_i8 hblk (by omega),
    fun _ _ ⟨a, b⟩ => by
      subst a; subst b; have h1 := ts_i8 hblk (off := len.toNat) hlt
      rwa [show bv64 len.toNat = len by simp [bv64]] at h1, ?_⟩
  split
  · ts_simp; exact ⟨fun _ _ ⟨a, b⟩ => a ▸ b ▸ h112, fun _ _ ⟨a, b⟩ => a ▸ b ▸ h120, ts_c512 hst hw0⟩
  · ts_simp; exact ⟨ts_c512 hst hw0, ts_for fun i hi => by
      ts_simp; rintro _ _ ⟨rfl, rfl⟩; exact ts_w (t := i64) hblk (by show 8 * i + 8 ≤ 128; omega),
      fun _ _ ⟨a, b⟩ => a ▸ b ▸ h112, fun _ _ ⟨a, b⟩ => a ▸ b ▸ h120, ts_c512 hst hw0⟩

private theorem ts_nk384 {m : Mem 64} {kblk key klen kptr work : BitVec 64}
    (hkblk : RegIn m kblk 128) (hwork : RegIn m work 320) :
    TSIn m (Sha384.hmacNormKey384Leak kblk key klen kptr work) := by
  dsimp only [Sha384.hmacNormKey384Leak, Sha384.sha384MemzeroLeak]
  refine ts_app.mpr ⟨by
    simp only [show (128#64 = 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]; ts_simp
    exact ts_dw fun i hi => by
      ts_simp; rintro _ _ ⟨rfl, rfl⟩
      simpa using ts_i8 hkblk (by have : (128#64 : BitVec 64).toNat = 128 := rfl; omega), ?_⟩
  split
  · dsimp only [Sha384.sha384HashKLeak, Sha384.sha384InitIvLeak]; split
    · have hst : RegIn m work 64 := fun j hj => hwork j (by omega)
      have hwk := regIn_sub hwork (off := 64) (k := 256) (by omega)
      have hrem : (klen &&& 127#64).toNat < 128 := by
        rw [BitVec.toNat_and, show (127#64 : BitVec 64).toNat = 127 from rfl]
        exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      ts_simp; exact ⟨ts_st8_64 hst,
        ts_for fun _ _ => by ts_simp; exact ts_c512 hst (fun j hj => hwk j (by omega)),
        ts_ft512 hst hwk hrem, ts_for fun i hi => by
          ts_simp; rintro _ _ ⟨rfl, rfl⟩
          exact ts_w (t := i64) hkblk (by show 8 * i + 8 ≤ 128; omega)⟩
    · ts_simp
  · dsimp only [Sha384.sha384CopyBytesLeak]; ts_simp; split
    · ts_simp
    · ts_simp; exact ts_dw fun i hi => by
        ts_simp; rintro _ _ ⟨rfl, rfl⟩; simpa using ts_i8 hkblk (by omega)

private theorem fbr_w {ro : RoState} {m_wr m_frame : Mem 64} {R : Mem 64 → Prop} {p : BitVec 64}
    {bs : List UInt8} (hwf : m_wr.inter m_frame = ∅) (hR : R m_frame)
    (hfr : FBR ro (m_wr.union m_frame) R p bs) :
    m_wr.inter (bs.At p) = ∅ ∧ ∀ (k : BitVec 64) (b : UInt8), (bs.At p)[k]? = some b →
      (roLoadMem ro.mem (m_wr.union m_frame))[k]? = some b := by
  rcases hfr with hram | ⟨hro_disj, _, hro⟩
  · obtain ⟨_, hsub⟩ := hram m_frame hR; rcases sep_iff.mp hsub with ⟨_, _, rfl, hd12, rfl, _⟩
    refine ⟨eq_empty_iff_forall_not_mem.mpr fun k hk => by
        rw [inter_eq, mem_inter_iff] at hk
        exact nmem_ie hwf hk.1 (by rw [union_eq, mem_union_iff]; exact Or.inl hk.2),
      fun k b hk => by
        have hn2 := nmem_ie hd12 (k := k) (mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl))
        rw [roLoadMem, union_eq, getElem?_union, union_eq, getElem?_union, union_eq, getElem?_union,
          getElem?_eq_none hn2, Option.none_or, hk, Option.some_or, Option.some_or]⟩
  · rcases sep_iff.mp hro with ⟨_, _, hro_eq, hd12, rfl, _⟩
    have hsub : ∀ k b, (bs.At p)[k]? = some b → ro.mem[k]? = some b := fun k b hk => by
      have hn2 := nmem_ie hd12 (k := k) (mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl))
      rw [← hro_eq, union_eq, getElem?_union, getElem?_eq_none hn2, Option.none_or, hk]
    refine ⟨eq_empty_iff_forall_not_mem.mpr fun k hk => by
        rw [inter_eq, mem_inter_iff] at hk
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (mem_iff_isSome_getElem?.mp hk.2)
        exact nmem_ie hro_disj (by rw [union_eq, mem_union_iff]; exact Or.inl hk.1)
          (mem_iff_isSome_getElem?.mpr (by simp [hsub k b hb])), fun k b hk => by
        have hk_ro := hsub k b hk; have hnm : k ∉ m_wr.union m_frame := fun hm =>
          nmem_ie hro_disj hm (mem_iff_isSome_getElem?.mpr (by simp [hk_ro]))
        rw [roLoadMem, union_eq, getElem?_union, getElem?_eq_none hnm, Option.none_or, hk_ro]⟩

private theorem sep_cr {P : Mem 64 → Prop} {m₁ m₂ : Mem 64} (hd : m₁.inter m₂ = ∅)
    (h : (P ⋆ Eq m₂) (m₁.union m₂)) : P m₁ := by
  rcases sep_iff.mp h with ⟨a, _, hu, hab, ha, rfl⟩
  have hEq : a = m₁ := ext_getElem? fun k => by
    have hk := congrArg (fun mp => mp[k]?) hu; simp only [union_eq, getElem?_union] at hk
    cases h2 : m₂[k]? with
    | none => simpa [h2] using hk
    | some _ =>
      have hk2 : k ∈ m₂ := mem_iff_isSome_getElem?.mpr (by simp [h2])
      rw [getElem?_eq_none (fun hka => nmem_ie hab hka hk2),
          getElem?_eq_none (fun hk1 => nmem_ie hd hk1 hk2)]
  exact hEq ▸ ha

private theorem b2r {a : BitVec 64} {bs : List UInt8} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hl : bs.length = n) (hm : (Eq (bs.At a) ⋆ R) m) : (region a n ⋆ R) m :=
  sep_mono (fun _ h => ⟨bs, hl, h.symm⟩) hm

private theorem arr32_reg {a : BitVec 64} (xs : List (BitVec 32)) {n : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hl : xs.length = n) (hn : 4 * n ≤ 2 ^ 64) (h : (array (t := i32) a xs ⋆ R) m) :
    (region a (4 * n) ⋆ R) m :=
  sep_mono (P := array (t := i32) a xs) (fun _ => array_i32_to_region_len hl hn) h

private theorem arr64_reg {a : BitVec 64} (xs : List (BitVec 64)) {n : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hl : xs.length = n) (hn : 8 * n ≤ 2 ^ 64) (h : (array64 a xs ⋆ R) m) :
    (region a (8 * n) ⋆ R) m :=
  sep_mono (P := array64 a xs) (fun _ => array64_to_region_len hl hn) h

private theorem arr32_k256 {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array (t := i32) a HmacHkdf.KList ⋆ R) m) : (region a 256 ⋆ R) m :=
  arr32_reg HmacHkdf.KList (n := 64) (by decide) (by decide) h

private theorem arr64_k512 {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 a Sha384.k512Words ⋆ R) m) : (region a 640 ⋆ R) m :=
  arr64_reg Sha384.k512Words (n := 80) (by decide) (by decide) h

private theorem arr64_st512 {a : BitVec 64} (s : Sha512.Spec.State512) {R : Mem 64 → Prop}
    {m : Mem 64} (h : (array64 a s.toList ⋆ R) m) : (region a 64 ⋆ R) m :=
  arr64_reg s.toList (n := 8) (Sha512.Spec.state512_toList_length s) (by decide) h

private theorem sha256Ctx_reg {acc : List UInt8} {ctx : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (HmacHkdf.Sha256CtxMem acc ctx ⋆ R) m) : (region ctx 160 ⋆ R) m := by
  refine sep_mono (fun m0 hctx => ?_) hm; dsimp only [HmacHkdf.Sha256CtxMem] at hctx
  have ha := arr32_reg (HmacHkdf.sha256Chain acc).toWords (n := 8) rfl (by decide) (by fperm hctx)
  have htlL : (HmacHkdf.sha256Tail acc).length = acc.length % 64 := by
    simp [HmacHkdf.sha256Tail, List.length_drop]; omega
  have hb := b2r htlL (by fperm ha : (Eq ((HmacHkdf.sha256Tail acc).At _) ⋆ _) m0)
  have hsp : region (ctx + 32#64) 64 = (region (ctx + 32#64) (acc.length % 64) ⋆
      region (ctx + 32#64 + bv64 (acc.length % 64)) (64 - acc.length % 64)) := by
    simpa [show acc.length % 64 + (64 - acc.length % 64) = 64 by omega] using
      FC.RegionBytes.region_split_eq (a := ctx + 32#64) (n1 := acc.length % 64)
        (n2 := 64 - acc.length % 64) (by omega) (by omega)
  rw [@FC.RegionBytes.region_split_eq ctx 96 64 160 rfl (by decide),
    @FC.RegionBytes.region_split_eq ctx 32 64 96 rfl (by decide), hsp]; fperm hb

private theorem ro_lift {Ψ : RoState → CodeSpecEnv} {ro : RoState} {fn : Fn} (hmem : fn ∈ hsFns)
    {xs m Q X} {P_wr R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8} (hm : (P_wr ⋆ R) m)
    (hfr : FBR ro m R p bs) {P_out : Tup Val fn.rs → Mem 64 → Prop} {leak : LeakTrace}
    (hwp : ∀ m_wr, P_wr m_wr → m_wr.inter (bs.At p) = ∅ →
      bsslCryptoBaseEnv fn.name fn.as fn.rs xs (m_wr.union (bs.At p))
        (fun r m' => (P_out r ⋆ Eq (bs.At p)) m') (fun _ _ _ _ => False))
    (hct : ∀ m_wr, P_wr m_wr → m_wr.inter (bs.At p) = ∅ →
      bsslCryptoBaseCtEnv.call fn.name fn.as fn.rs xs (m_wr.union (bs.At p)) []
        (fun _ _ tr => tr = leak) (fun _ _ _ _ _ => False))
    (hleak : ∀ m_wr, P_wr m_wr → TSIn m_wr leak)
    (hQ : ∀ r m', (P_out r ⋆ R) m' → Q r m') : M7E Ψ ro fn.name fn.as fn.rs xs m Q X := by
  rcases sep_iff.mp hm with ⟨m_wr, m_frame, rfl, hwf, hm_wr, hRm⟩
  obtain ⟨hdisj_r, hread⟩ := fbr_w hwf hRm hfr
  exact m7_roRead Ψ ro hmem xs (m_wr.union m_frame) Q X ⟨m_wr, m_frame, bs.At p, [], fun r m' w =>
    (P_out r ⋆ Eq (bs.At p)) m' ∧ w.2 = leak, sepEq.mpr ⟨rfl, hwf⟩, hdisj_r, hread, ⟨fun r m' _ =>
    (P_out r ⋆ Eq (bs.At p)) m', fun _ _ tr => tr = leak, fun _ _ _ _ _ => False, fun _ _ _ _ _ =>
    False, hwp m_wr hm_wr hdisj_r, hct m_wr hm_wr hdisj_r, fun _ _ _ _ h1 h2 => ⟨h1, h2⟩, fun _ _ _
    _ _ _ _ e => False.elim e⟩, fun _ _ ⟨⟨⟩, _⟩ ⟨_, htr⟩ => htr ▸ ts_to_disj hdisj_r (hleak m_wr
    hm_wr), fun r _ _ hwr' _ ⟨hpost, _⟩ m_out hm_out => hQ r m_out (sep_mono (fun _ h => h ▸ sep_cr
    hwr' hpost) (sep_mono_r (fun _ h => h ▸ hRm) hm_out))⟩

private theorem reg_deq {a : BitVec 64} {n : Nat} {m₁ m₂ : Mem 64} (h1 : region a n m₁)
    (h2 : region a n m₂) : domEq m₁ m₂ := by
  rcases h1 with ⟨_, hl1, rfl⟩; rcases h2 with ⟨_, hl2, rfl⟩; intro k
  simp only [mem_At_iff, hl1, hl2]

private theorem fbr_st1 {ro : RoState} {m0 m1 m_frame : Mem 64} {a1 : BitVec 64} {n1 : Nat}
    {Q1 R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8} (hRm : R m_frame)
    (h0 : (region a1 n1 ⋆ Eq m_frame) m0) (h1 : (region a1 n1 ⋆ Eq m_frame) m1)
    (hfr : FBR ro m0 R p bs) : FBR ro m1 (Q1 ⋆ Eq m_frame) p bs := by
  rcases hfr with hram | ⟨hd0, R_ro, hro⟩
  · exact Or.inl fun _ hpr => by
      rcases sep_iff.mp hpr with ⟨m1', _, rfl, hd, _, rfl⟩; obtain ⟨R', h2⟩ := hram m_frame hRm
      exact ⟨R' ⋆ Eq m1', by have h := sep_iff.mpr ⟨m1', m_frame, rfl, hd, rfl, h2⟩; fperm h⟩
  · refine Or.inr ⟨?_, R_ro, hro⟩
    rcases sep_iff.mp h0 with ⟨_, _, rfl, _, hx0, rfl⟩
    rcases sep_iff.mp h1 with ⟨_, _, rfl, _, hx1, rfl⟩
    rw [eq_empty_iff_forall_not_mem]; intro k hk; rw [inter_eq, mem_inter_iff] at hk
    apply nmem_ie hd0 _ hk.2; simp only [union_eq, mem_union_iff] at hk ⊢
    rcases hk.1 with hx | hf
    · exact Or.inl ((reg_deq hx1 hx0 k).mp hx)
    · exact Or.inr hf

private theorem fbr_drop {ro : RoState} {m : Mem 64} {R : Mem 64 → Prop} {p : BitVec 64}
    {bs : List UInt8} {off : Nat} (hle : off ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (h : FBR ro m R p bs) : FBR ro m R (p + bv64 off) (bs.drop off) := by
  have hsp : ∀ (m0 : Mem 64) (F : Mem 64 → Prop), (Eq (bs.At p) ⋆ F) m0 →
      ∃ F', (Eq ((bs.drop off).At (p + bv64 off)) ⋆ F') m0 := fun _ F h0 => by
    have h1 := Mem.At_append_sep (bs.take off) (bs.drop off) p
      (by simp [List.length_take, List.length_drop]; omega)
    rw [List.take_append_drop, List.length_take_of_le hle] at h1; rw [h1] at h0
    exact ⟨Eq ((bs.take off).At p) ⋆ F, by fperm h0⟩
  exact h.elim (fun hr => Or.inl fun mr hmr => let ⟨R', h2⟩ := hr mr hmr; hsp mr R' h2)
    (fun ⟨hd, R_ro, hro⟩ => Or.inr ⟨hd, hsp ro.mem R_ro hro⟩)

private theorem s384_sat {fn : Fn} {S : Spec fn.as fn.rs} (hm : fn ∈ Sha384.boringSha384Fns)
    (hS : SpecEntry.ofFn fn S ∈ Sha384.boringSha384SpecTbl) {xs m Q X} (h : S xs m Q X) :
    bsslCryptoBaseEnv fn.name fn.as fn.rs xs m Q X := by
  rw [(d_s3 hm).1]; exact Sha384.boringSha384Env_sat.has_of_noExit_false hS rfl xs m Q X h

private theorem m7_wp_hs {Ψ ro} (g : Fn) {S : Spec g.as g.rs}
    (hw : ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro (M7E Ψ ro) (Ψ ro) g.body xs m Q X)
    (hg : g ∈ hsFns := by
      dsimp only [hsFns]; rw [List.mem_append]
      first | (left; dsimp only [HmacHkdf.bsslHmacHkdfFns]; mem_list; done)
            | (right; dsimp only [Sha384.boringSha384Fns]; mem_list; done)) :
    (M7E Ψ ro).Has g.name S := bsslTls13M7Env_has_of_wp (by
  simp only [hsFns, bsslTls13M7Fns, bsslM7CryptoBaseFns, bsslCryptoBaseFns, List.mem_append]
    at hg ⊢
  rcases hg with h | h <;> simp [h]) hw

private theorem m7_hb {Ψ : RoState → CodeSpecEnv} {ro : RoState} {fn : Fn}
    (hmem : fn ∈ HmacHkdf.bsslHmacHkdfFns := by dsimp only [HmacHkdf.bsslHmacHkdfFns]; mem_list) :
    (M7E Ψ ro).Has fn.name (HmacHkdf.bsslHmacHkdfEnv fn.name fn.as fn.rs) := by
  have hmBase : fn ∈ bsslCryptoBaseFns := by simp [bsslCryptoBaseFns, hmem]
  have h0 := bsslTls13M7Env_has_cryptoBase Ψ ro fn (List.mem_append_left _ hmBase)
  have hni : fn.name ∉ bsslP384Names := by
    have hnd : (bsslCryptoBaseFns.map Fn.name ++ bsslP384Names).Nodup :=
      listNodup_nodup (by t_kernel_rfl)
    exact fun hx =>
      (List.nodup_append.mp hnd).2.2 fn.name (List.mem_map_of_mem hmBase) fn.name hx rfl
  have heq : bsslM7CryptoBaseEnv fn.name fn.as fn.rs =
      HmacHkdf.bsslHmacHkdfEnv fn.name fn.as fn.rs := by
    dsimp only [bsslM7CryptoBaseEnv]; rw [ite_eq_right hni, (d_hm hmem).1]
  rwa [heq] at h0

private theorem m7_sb {Ψ : RoState → CodeSpecEnv} {ro : RoState} {fn : Fn} {S : Spec fn.as fn.rs}
    (hmem : fn ∈ Sha384.boringSha384Fns := by dsimp only [Sha384.boringSha384Fns]; mem_list)
    (hmemS : SpecEntry.ofFn fn S ∈ Sha384.boringSha384SpecTbl := by
      dsimp only [Sha384.boringSha384SpecTbl]; mem_list) : (M7E Ψ ro).Has fn.name S := by
  have hmBase : fn ∈ bsslCryptoBaseFns := by simp [bsslCryptoBaseFns, hmem]
  have h0 := bsslTls13M7Env_has_cryptoBase Ψ ro fn (List.mem_append_left _ hmBase)
  have hni : fn.name ∉ bsslP384Names := by
    have hnd : (bsslCryptoBaseFns.map Fn.name ++ bsslP384Names).Nodup :=
      listNodup_nodup (by t_kernel_rfl)
    exact fun hx =>
      (List.nodup_append.mp hnd).2.2 fn.name (List.mem_map_of_mem hmBase) fn.name hx rfl
  intro xs m Q X hS
  refine h0 xs m Q X ?_
  dsimp only [bsslM7CryptoBaseEnv]; rw [ite_eq_right hni]
  exact s384_sat hmem hmemS hS

/-! ## 1. Workspace-Framed RO `hmac_sha256` & `hmac_sha384` -/

private def nk256RoS (ro : RoState) : Spec [i64, i64, i64, i64, i64] [] :=
  fun (kblk, key, klen, kptr, ctx, ()) m Q _ =>
    ∃ (kbs : List UInt8) (R : Mem 64 → Prop), klen.toNat = kbs.length ∧ kbs.length < 2 ^ 61 ∧
      (region kblk 64 ⋆ array (t := i32) kptr HmacHkdf.KList ⋆ region ctx 160 ⋆ R) m ∧
      FBR ro m R key kbs ∧
      ∀ m', (Eq ((HmacHkdf.hmacNormalizeKey kbs).At kblk) ⋆
        array (t := i32) kptr HmacHkdf.KList ⋆ region ctx 160 ⋆ R) m' → Q () m'

private def u256RoS (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, total, data, len, kptr, ()) m Q _ =>
    ∃ (acc sbs : List UInt8) (R : Mem 64 → Prop), total.toNat = acc.length ∧
      len.toNat ≤ sbs.length ∧ sbs.length ≤ 2 ^ 64 ∧ acc.length + len.toNat < 2 ^ 61 ∧
      (HmacHkdf.Sha256CtxMem acc ctx ⋆ array (t := i32) kptr HmacHkdf.KList ⋆ R) m ∧
      FBR ro m R data sbs ∧
      ∀ m', (HmacHkdf.Sha256CtxMem (acc ++ sbs.take len.toNat) ctx ⋆
        array (t := i32) kptr HmacHkdf.KList ⋆ R) m' →
        Q (bv64 (acc.length + len.toNat), ()) m'

private theorem m7_nk256 (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (M7E Ψ ro).Has "hmac_norm_key" (nk256RoS ro) := by
  have hm1 : HmacHkdf.hmacNormKeyFn ∈ HmacHkdf.bsslHmacHkdfFns := by
    dsimp only [HmacHkdf.bsslHmacHkdfFns]; mem_list
  rintro ⟨kblk, key, klen, kptr, ctx, ⟨⟩⟩ m Q X ⟨kbs, R, hklen, hklt, hm, hfr, hQ⟩
  refine ro_lift (fn := HmacHkdf.hmacNormKeyFn) (List.mem_append_left _ hm1)
    (P_wr := region kblk 64 ⋆ array (t := i32) kptr HmacHkdf.KList ⋆ region ctx 160)
    (P_out := fun _ => Eq ((HmacHkdf.hmacNormalizeKey kbs).At kblk) ⋆
      array (t := i32) kptr HmacHkdf.KList ⋆ region ctx 160)
    (leak := HmacHkdf.hmacNormKeyLeak kblk key klen kptr ctx) (by fperm hm) hfr ?_ ?_
    (fun _ hmw => ts_nk256
      (regIn_sep (R := array (t := i32) kptr HmacHkdf.KList ⋆ region ctx 160) (by fperm hmw))
      (regIn_sep (R := region kblk 64 ⋆ array (t := i32) kptr HmacHkdf.KList) (by fperm hmw)))
    (fun _ m' hm' => hQ m' (by fperm hm'))
  · intro m_wr hmw hd0; rw [(d_hm hm1).1]
    have h1 := sep_iff.mpr ⟨m_wr, kbs.At key, rfl, hd0, hmw, rfl⟩
    exact ⟨kbs, emp, hklen, hklt, by fperm h1, fun _ h => by dsimp only; fperm h⟩
  · intro m_wr hmw hd0; rw [(d_hm hm1).2]
    have h1 := b2r (n := klen.toNat) hklen.symm
      (by fperm (sep_iff.mpr ⟨m_wr, kbs.At key, rfl, hd0, hmw, rfl⟩))
    exact ⟨emp, by fperm (arr32_k256 (by fperm h1)), fun _ _ => rfl⟩

private theorem m7_u256 (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (M7E Ψ ro).Has "sha256_ctx_update" (u256RoS ro) := by
  have hm1 : HmacHkdf.sha256CtxUpdateFn ∈ HmacHkdf.bsslHmacHkdfFns := by
    dsimp only [HmacHkdf.bsslHmacHkdfFns]; mem_list
  rintro ⟨ctx, total, data, len, kptr, ⟨⟩⟩ m Q X ⟨acc, sbs, R, htot, hle, hle64, hlt, hm, hfr, hQ⟩
  refine ro_lift (fn := HmacHkdf.sha256CtxUpdateFn) (List.mem_append_left _ hm1)
    (P_wr := HmacHkdf.Sha256CtxMem acc ctx ⋆ array (t := i32) kptr HmacHkdf.KList)
    (P_out := fun r m' => r = (bv64 (acc.length + len.toNat), ()) ∧
      (HmacHkdf.Sha256CtxMem (acc ++ sbs.take len.toNat) ctx ⋆
        array (t := i32) kptr HmacHkdf.KList) m')
    (leak := HmacHkdf.sha256CtxUpdateLeak ctx total data len kptr) (by fperm hm) hfr ?_ ?_
    (fun _ hmw => ts_u256 (regIn_sep (sha256Ctx_reg hmw)))
    (fun r m' hm' => by
      rcases sep_iff.mp hm' with ⟨m1, m2, rfl, h0, ⟨rfl, hm1'⟩, hm2'⟩
      exact hQ _ (by have h := sep_iff.mpr ⟨m1, m2, rfl, h0, hm1', hm2'⟩; fperm h))
  · intro m_wr hmw hd0; rw [(d_hm hm1).1]
    have h1 := sep_iff.mpr ⟨m_wr, sbs.At data, rfl, hd0, hmw, rfl⟩
    refine ⟨acc, sbs, emp, htot, hle, hle64, hlt, by fperm h1, fun _ h => ?_⟩
    rcases sep_iff.mp (by fperm h : ((HmacHkdf.Sha256CtxMem _ ctx ⋆
      array (t := i32) kptr HmacHkdf.KList) ⋆ Eq (sbs.At data)) _) with ⟨a, b, rfl, hab, ha, hb⟩
    exact sep_iff.mpr ⟨a, b, rfl, hab, ⟨rfl, ha⟩, hb⟩
  · intro m_wr hmw hd0; rw [(d_hm hm1).2]
    have h1 := sha256Ctx_reg (by fperm (sep_iff.mpr ⟨m_wr, sbs.At data, rfl, hd0, hmw, rfl⟩))
    have h3 := b2r (n := sbs.length) rfl (by fperm (arr32_k256 (by fperm h1)) :
      (Eq (sbs.At data) ⋆ _) _)
    rw [show region data sbs.length = (region data len.toNat ⋆ region (data + bv64 len.toNat)
      (sbs.length - len.toNat)) from @region_split_eq data len.toNat (sbs.length - len.toNat)
        sbs.length (by omega) (by omega)] at h3
    exact ⟨_, by fperm h3, fun _ _ => rfl⟩

/-- Workspace-framed `hmac_sha256` spec: `key` and `msg` only need `FBR` against `region work`
(permitting arbitrary overlap with `out` or `.rodata`!). -/
private def hm256WorkRoS (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, work, ()) m Q _ =>
    if klen.toNat < HmacHkdf.maxMsgBytes ∧ mlen.toNat < HmacHkdf.maxMsgBytes then
      ∃ (kbs mbs : List UInt8) (m0 : Mem 64) (R R_extra : Mem 64 → Prop),
        klen.toNat = kbs.length ∧ mlen.toNat = mbs.length ∧
        (region out 32 ⋆ R) m0 ∧
        (region work HmacHkdf.hmacWorkBytes ⋆ (Eq m0 ⋆ R_extra)) m ∧
        FBR ro m (Eq m0 ⋆ R_extra) key kbs ∧ FBR ro m (Eq m0 ⋆ R_extra) msg mbs ∧
        ∀ m', (Eq ((HmacHkdf.hmacSha256 kbs mbs).At out) ⋆
          Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At work) ⋆ R ⋆ R_extra) m' →
          Q (1#64, ()) m'
    else Q (0#64, ()) m

private theorem sp576 (w : BitVec 64) : region w 576 = (region w 256 ⋆ region (w + 256#64) 160 ⋆
    region (w + 416#64) 64 ⋆ region (w + 480#64) 64 ⋆ region (w + 544#64) 32) := by
  have s1 := @region_split_eq w 256 320 576 rfl (by decide)
  have s2 := @region_split_eq (w + 256#64) 160 160 320 rfl (by decide)
  rw [bv_aa _ _ _ 416#64 rfl] at s2
  have s3 := @region_split_eq (w + 416#64) 64 96 160 rfl (by decide)
  rw [bv_aa _ _ _ 480#64 rfl] at s3
  have s4 := @region_split_eq (w + 480#64) 64 32 96 rfl (by decide)
  rw [bv_aa _ _ _ 544#64 rfl] at s4
  rw [s1, s2, s3, s4]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem m7_hm256Work (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (M7E Ψ ro).Has "hmac_sha256" (hm256WorkRoS ro) := by
  open HmacHkdf in
  let hb (fn : Fn) (h : fn ∈ bsslHmacHkdfFns := by dsimp only [bsslHmacHkdfFns]; mem_list) :=
    m7_hb (Ψ := Ψ) (ro := ro) h
  have hK := hb sha256InitKFn; have hIv := hb sha256InitIvFn; have hXor := hb hmacXorPad64Fn
  have hUB := hb sha256CtxUpdateFn; have hFin := hb sha256CtxFinalFn
  have hOut := hb hmacOuterHashFn; have hZr := hb hmacMemzeroFn
  have hNK := m7_nk256 Ψ ro; have hUR := m7_u256 Ψ ro; refine m7_wp_hs hmacSha256Fn ?_
  rintro ⟨out, key, klen, msg, mlen, work, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, hmacSha256Fn, hmacSha256Body, hm256WorkRoS] at hspec ⊢
  by_cases hok : klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec
    rcases hspec with ⟨kbs, mbs, m0, R, R_extra, hklen, hmlen, hm0_out, hm, hfrK, hfrM, hQ⟩
    rcases sep_iff.mp hm with ⟨m_wr0, m_frame, rfl, hwf0, hm_wr0, hRm⟩
    have hRmOut : (region out 32 ⋆ (R ⋆ R_extra)) m_frame := by
      have h := sep_mono (fun _ heq => heq ▸ hm0_out) hRm; fperm h
    have hm0_reg : (region work 576 ⋆ Eq m_frame) (m_wr0.union m_frame) :=
      sep_iff.mpr ⟨m_wr0, m_frame, rfl, hwf0, hm_wr0, rfl⟩
    have hkNb : (bv64 maxMsgBytes).ule klen = false := by
      have h := hok.1; simp [BitVec.ule, bv64, BitVec.toNat_ofNat, maxMsgBytes] at h ⊢; omega
    have hmNb : (bv64 maxMsgBytes).ule mlen = false := by
      have h := hok.2; simp [BitVec.ule, bv64, BitVec.toNat_ofNat, maxMsgBytes] at h ⊢; omega
    have hkLt : kbs.length < 2 ^ 61 := Nat.lt_trans (hklen ▸ hok.1) (by decide)
    have hmLt : mbs.length < 2 ^ 60 := by have h := hok.2; simp [maxMsgBytes] at h; omega
    let k0 := hmacNormalizeKey kbs; have hk0L : k0.length = 64 := hmacNormalizeKey_length kbs
    let ipadBs := xorPad k0 0x36; let opadBs := xorPad k0 0x5c
    have hipadL : ipadBs.length = 64 := by simp [ipadBs, xorPad_length, hk0L]
    have hopadL : opadBs.length = 64 := by simp [opadBs, xorPad_length, hk0L]
    have hm_sp := hm0_reg; rw [sp576 work] at hm_sp; sym => fsteps; ftactic =>
    refine hcall hK ⟨_, by fperm hm_sp, ?_⟩; intro m1 hm1; sym => fsteps; ftactic =>
    have hm1_r : (region work 576 ⋆ Eq m_frame) m1 := by
      rw [sp576 work]; fperm (arr32_k256 (by fperm hm1))
    have hfrK1 := fbr_st1 (Q1 := region (work + 480#64) 64 ⋆ region (work + 544#64) 32)
      hRm hm0_reg hm1_r hfrK
    refine hcall hNK ⟨kbs, _, hklen, hkLt, by fperm hm1, hfrK1, ?_⟩; intro m2 hm2
    refine hcall hXor ⟨k0, 0x36, _, ipadWord64_eq_rep, hk0L, by fperm hm2, ?_⟩
    intro m3 hm3; dsimp only [Arg.val] at hm3
    have hsp160 : region (work + 256) 160 = (region (work + 256#64) 32 ⋆
        region (work + 256#64 + 32#64) 64 ⋆ region (work + 256#64 + 96#64) 64) := by
      have s1 := @region_split_eq (work + 256#64) 32 128 160 rfl (by decide)
      have s2 := @region_split_eq (work + 256#64 + 32#64) 64 64 128 rfl (by decide)
      rw [bv_aa (work + 256#64) 32#64 64#64 96#64 rfl] at s2; change region (work + 256#64) 160 = _
      rw [s1, s2]; funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
    rw [hsp160] at hm3; refine hcall hIv ⟨_, by fperm hm3, ?_⟩; intro m4 hm4
    have hctx0 : (Sha256CtxMem [] (work + 256#64) ⋆ (array (t := i32) work KList ⋆
        Eq (k0.At (work + 416#64)) ⋆ Eq (ipadBs.At (work + 480#64)) ⋆
        region (work + 544#64) 32 ⋆ Eq m_frame)) m4 := by
      dsimp only [Sha256CtxMem]; rw [show sha256Tail [] = [] from rfl, ← eq_nil_At]
      simp only [List.length_nil, Nat.zero_mod, Nat.sub_zero, BitVec.ofNat_eq_ofNat,
        BitVec.add_zero]
      change ((array (t := i32) (work + 256#64) Sha256.H0.toWords ⋆ emp ⋆
        region (work + 256#64 + 32#64) 64 ⋆ region (work + 256#64 + 96#64) 64) ⋆ _) m4; fperm hm4
    refine hcall hUB ⟨[], ipadBs, _, rfl, by simp [hipadL], by omega, by decide, by fperm hctx0, ?_⟩
    intro m5 hm5; dsimp only [Arg.val] at hm5
    rw [show [] ++ ipadBs.take (64 : BitVec 64).toNat = ipadBs by
      simp [List.take_of_length_le (Nat.le_of_eq hipadL)]] at hm5
    have hm5_r : (region work 576 ⋆ Eq m_frame) m5 := by
      rw [sp576 work]
      have h1 := arr32_k256 (by fperm (sha256Ctx_reg (by fperm hm5 : (Sha256CtxMem ipadBs _ ⋆ _)
        m5)))
      have h2 := b2r hk0L (by fperm h1 : (Eq (k0.At (work + 416#64)) ⋆ _) m5)
      fperm (b2r hipadL (by fperm h2 : (Eq (ipadBs.At (work + 480#64)) ⋆ _) m5))
    have hfrM5 := fbr_st1 (Q1 := Eq (k0.At (work + 416#64)) ⋆ Eq (ipadBs.At (work + 480#64)) ⋆
      region (work + 544#64) 32) hRm hm0_reg hm5_r hfrM
    refine hcall hUR ⟨ipadBs, mbs, _, by simp [hipadL], by dsimp only [Arg.val]; omega, by omega,
      by dsimp only [Arg.val]; omega, by fperm hm5, hfrM5, ?_⟩; intro m6 hm6
    dsimp only [Arg.val] at hm6
    rw [show ipadBs ++ mbs.take mlen.toNat = ipadBs ++ mbs by
      rw [hmlen, List.take_of_length_le (Nat.le_refl _)]] at hm6
    refine hcall hFin ⟨ipadBs ++ mbs, _, by dsimp only [Arg.val]; simp [hipadL, hmlen]; omega,
      by simp [hipadL]; omega, by fperm hm6, ?_⟩; intro m7 hm7
    have hpad_r := b2r hipadL (by fperm hm7 : (Eq (ipadBs.At (work + 480#64)) ⋆ _) m7)
    refine hcall hXor ⟨k0, 0x5c, _, opadWord64_eq_rep, hk0L, by fperm hpad_r, ?_⟩; intro m8 hm8
    have hm8_out := sep_mono_r (fun _ h => h ▸ hRmOut)
      (by fperm hm8 : ((array (t := i32) work KList ⋆ region (work + 256#64) 160 ⋆
        Eq (k0.At (work + 416#64)) ⋆ Eq (opadBs.At (work + 480#64)) ⋆
        Eq ((sha256Digest (ipadBs ++ mbs)).At (work + 544#64))) ⋆ Eq m_frame) m8)
    refine hcall hOut ⟨opadBs, sha256Digest (ipadBs ++ mbs), _, hopadL, sha256Digest_length _,
      by fperm hm8_out, ?_⟩; intro m9 hm9
    have hm9_w : (region work 576 ⋆ Eq ((hmacSha256 kbs mbs).At out) ⋆ R ⋆ R_extra) m9 := by
      rw [sp576 work]; have h1 := arr32_k256 (by fperm hm9)
      have h2 := b2r hk0L (by fperm h1 : (Eq (k0.At (work + 416#64)) ⋆ _) m9)
      have h3 := b2r hopadL (by fperm h2 : (Eq (opadBs.At (work + 480#64)) ⋆ _) m9)
      change (_ ⋆ Eq ((sha256Digest (opadBs ++ sha256Digest (ipadBs ++ mbs))).At out) ⋆ _ ⋆ _) m9
      fperm (b2r (sha256Digest_length (ipadBs ++ mbs))
        (by fperm h3 : (Eq ((sha256Digest (ipadBs ++ mbs)).At (work + 544#64)) ⋆ _) m9))
    refine hcall hZr ⟨_, by fperm hm9_w, ?_⟩; intro m10 hm10; sym => fsteps; tactic => fperm hm10
  · rw [ite_eq_right hok] at hspec; sym => fsteps

private def nk384RoS (ro : RoState) : Spec [i64, i64, i64, i64, i64] [] :=
  fun (kblk, key, klen, kptr, work, ()) m Q _ =>
    ∃ (kbs : List UInt8) (R : Mem 64 → Prop), klen.toNat = kbs.length ∧ kbs.length < M512 ∧
      (region kblk 128 ⋆ array64 kptr Sha384.k512Words ⋆ region work 320 ⋆ R) m ∧
      FBR ro m R key kbs ∧
      ∀ m', (bytes kblk (Sha384.Spec.hmacNormalizeKey384 kbs) ⋆ array64 kptr Sha384.k512Words ⋆
        region work 320 ⋆ R) m' → Q () m'

private def cb512RoS (ro : RoState) : Spec [i64, i64, i64, i64, i64] [] :=
  fun (st, data, nblocks, kptr, wptr, ()) m Q _ =>
    ∃ (s : Sha512.Spec.State512) (bs : List UInt8) (R : Mem 64 → Prop),
      128 * nblocks.toNat ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (array64 st s.toList ⋆ array64 kptr Sha384.k512Words ⋆ region wptr 128 ⋆ R) m ∧
      FBR ro m R data bs ∧
      ∀ m', (array64 st (Sha512.Spec.sha512CompressBlocks nblocks.toNat s bs 0).toList ⋆
        array64 kptr Sha384.k512Words ⋆ region wptr 128 ⋆ R) m' → Q () m'

private def ft512RoS (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (st, tail, tlen, totalBytes, kptr, wk, ()) m Q _ =>
    ∃ (s : Sha512.Spec.State512) (tailBs : List UInt8) (R : Mem 64 → Prop),
      tlen.toNat = tailBs.length ∧ tailBs.length < 128 ∧
      (array64 st s.toList ⋆ array64 kptr Sha384.k512Words ⋆ region wk Sha384.finalizeWorkBytes ⋆
        R) m ∧ FBR ro m R tail tailBs ∧
      ∀ m', (array64 st (Sha512.Spec.sha512FinalizeTail s tailBs totalBytes.toNat).toList ⋆
        array64 kptr Sha384.k512Words ⋆ region wk Sha384.finalizeWorkBytes ⋆ R) m' → Q () m'

private theorem m7_nk384 (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (M7E Ψ ro).Has "hmac_norm_key384" (nk384RoS ro) := by
  have hm2 : Sha384.hmacNormKey384Fn ∈ Sha384.boringSha384Fns := by
    dsimp only [Sha384.boringSha384Fns]; mem_list
  rintro ⟨kblk, key, klen, kptr, work, ⟨⟩⟩ m Q X ⟨kbs, R, hklen, hklt, hm, hfr, hQ⟩
  refine ro_lift (fn := Sha384.hmacNormKey384Fn) (List.mem_append_right _ hm2)
    (P_wr := region kblk 128 ⋆ array64 kptr Sha384.k512Words ⋆ region work 320)
    (P_out := fun _ => bytes kblk (Sha384.Spec.hmacNormalizeKey384 kbs) ⋆
      array64 kptr Sha384.k512Words ⋆ region work 320)
    (leak := Sha384.hmacNormKey384Leak kblk key klen kptr work) (by fperm hm) hfr ?_ ?_
    (fun _ hmw => ts_nk384
      (regIn_sep (R := array64 kptr Sha384.k512Words ⋆ region work 320) (by fperm hmw))
      (regIn_sep (R := region kblk 128 ⋆ array64 kptr Sha384.k512Words) (by fperm hmw)))
    (fun _ m' hm' => hQ m' (by fperm hm'))
  · intro m_wr hmw hd0; have h1 := sep_iff.mpr ⟨m_wr, kbs.At key, rfl, hd0, hmw, rfl⟩
    exact s384_sat hm2 (S := Sha384.hmacNormKey384Spec)
      (by dsimp only [Sha384.boringSha384SpecTbl]; mem_list)
      ⟨kbs, emp, hklen, hklt, by dsimp only [bytes]; fperm h1, fun _ h =>
        by dsimp only [bytes] at h ⊢; fperm h⟩
  · intro m_wr hmw hd0; rw [(d_s3 hm2).2]
    have h1 := b2r (n := klen.toNat) hklen.symm
      (by fperm (sep_iff.mpr ⟨m_wr, kbs.At key, rfl, hd0, hmw, rfl⟩))
    exact ⟨hklen ▸ hklt, emp, by fperm (arr64_k512 (by fperm h1)), fun _ _ => rfl⟩

private theorem m7_cb512 (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (M7E Ψ ro).Has "sha512_compress_blocks" (cb512RoS ro) := by
  have hm2 : Sha512.sha512CompressBlocksFn ∈ Sha384.boringSha384Fns := by
    dsimp only [Sha384.boringSha384Fns]; mem_list
  rintro ⟨st, data, nblocks, kptr, wptr, ⟨⟩⟩ m Q X ⟨s, bs, R, hle, hle64, hm, hfr, hQ⟩
  refine ro_lift (fn := Sha512.sha512CompressBlocksFn) (List.mem_append_right _ hm2)
    (P_wr := array64 st s.toList ⋆ array64 kptr Sha384.k512Words ⋆ region wptr 128)
    (P_out := fun _ => array64 st (Sha512.Spec.sha512CompressBlocks nblocks.toNat s bs 0).toList ⋆
      array64 kptr Sha384.k512Words ⋆ region wptr 128)
    (leak := Sha384.sha512CompressBlocksLeak st data nblocks kptr wptr) (by fperm hm) hfr ?_ ?_
    (fun _ hmw => ts_for fun _ _ => by
      ts_simp
      exact ts_c512 (regIn_sep (arr64_st512 s (R := array64 kptr Sha384.k512Words ⋆ region wptr 128)
        (by fperm hmw))) (regIn_sep (R := array64 st s.toList ⋆ array64 kptr Sha384.k512Words)
        (by fperm hmw)))
    (fun _ m' hm' => hQ m' (by fperm hm'))
  · intro m_wr hmw hd0; have h1 := sep_iff.mpr ⟨m_wr, bs.At data, rfl, hd0, hmw, rfl⟩
    exact s384_sat hm2 (S := Sha384.sha512CompressBlocksSpec)
      (by dsimp only [Sha384.boringSha384SpecTbl]; mem_list)
      ⟨s, bs, emp, hle, hle64, by dsimp only [bytes]; fperm h1, fun _ h =>
        by dsimp only [bytes] at h ⊢; fperm h⟩
  · intro m_wr hmw hd0; rw [(d_s3 hm2).2]
    have h1 := arr64_st512 s (by fperm (sep_iff.mpr ⟨m_wr, bs.At data, rfl, hd0, hmw, rfl⟩))
    have h2 := b2r (n := bs.length) rfl (by have h := arr64_k512 (by fperm h1); fperm h :
      (Eq (bs.At data) ⋆ _) _)
    exact ⟨bs.length, emp, hle, hle64, by fperm h2, fun _ _ => rfl⟩

private theorem m7_ft512 (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (M7E Ψ ro).Has "sha512_finalize_tail" (ft512RoS ro) := by
  have hm2 : Sha512.sha512FinalizeTailFn ∈ Sha384.boringSha384Fns := by
    dsimp only [Sha384.boringSha384Fns]; mem_list
  rintro ⟨st, tail, tlen, totalBytes, kptr, wk, ⟨⟩⟩ m Q X ⟨s, tailBs, R, htlen, hlt, hm, hfr, hQ⟩
  refine ro_lift (fn := Sha512.sha512FinalizeTailFn) (List.mem_append_right _ hm2)
    (P_wr := array64 st s.toList ⋆ array64 kptr Sha384.k512Words ⋆
      region wk Sha384.finalizeWorkBytes)
    (P_out := fun _ =>
      array64 st (Sha512.Spec.sha512FinalizeTail s tailBs totalBytes.toNat).toList ⋆
      array64 kptr Sha384.k512Words ⋆ region wk Sha384.finalizeWorkBytes)
    (leak := Sha384.sha512FinalizeTailLeak st tail tlen kptr wk) (by fperm hm) hfr ?_ ?_
    (fun _ hmw => ts_ft512 (regIn_sep (arr64_st512 s (R := array64 kptr Sha384.k512Words ⋆
      region wk Sha384.finalizeWorkBytes) (by fperm hmw)))
      (regIn_sep (R := array64 st s.toList ⋆ array64 kptr Sha384.k512Words) (by fperm hmw))
      (htlen ▸ hlt))
    (fun _ m' hm' => hQ m' (by fperm hm'))
  · intro m_wr hmw hd0; have h1 := sep_iff.mpr ⟨m_wr, tailBs.At tail, rfl, hd0, hmw, rfl⟩
    exact s384_sat hm2 (S := Sha384.sha512FinalizeTailSpec)
      (by dsimp only [Sha384.boringSha384SpecTbl]; mem_list)
      ⟨s, tailBs, emp, htlen, hlt, by dsimp only [bytes]; fperm h1, fun _ h =>
        by dsimp only [bytes] at h ⊢; fperm h⟩
  · intro m_wr hmw hd0; rw [(d_s3 hm2).2]
    have h1 := arr64_st512 s (by fperm (sep_iff.mpr ⟨m_wr, tailBs.At tail, rfl, hd0, hmw, rfl⟩))
    have h2 := b2r (n := tailBs.length) rfl (by have h := arr64_k512 (by fperm h1); fperm h :
      (Eq (tailBs.At tail) ⋆ _) _)
    exact ⟨tailBs.length, emp, htlen ▸ Nat.le_refl _, htlen ▸ hlt, by omega, by fperm h2,
      fun _ _ => rfl⟩

private def hm384WorkRoS (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, work, ()) m Q _ =>
    if klen.toNat < M512 ∧ mlen.toNat < M512 then
      ∃ (kbs mbs : List UInt8) (m0 : Mem 64) (R R_extra : Mem 64 → Prop),
        kbs.length = klen.toNat ∧ mbs.length = mlen.toNat ∧
        (region out 48 ⋆ R) m0 ∧
        (region work Sha384.hmacSha384WorkBytes ⋆ (Eq m0 ⋆ R_extra)) m ∧
        FBR ro m (Eq m0 ⋆ R_extra) key kbs ∧ FBR ro m (Eq m0 ⋆ R_extra) msg mbs ∧
        ∀ m', (bytes out (Sha384.Spec.hmacSha384 kbs mbs) ⋆
          bytes work (List.replicate Sha384.hmacSha384WorkBytes 0) ⋆ R ⋆ R_extra) m' →
          Q (1#64, ()) m'
    else Q (0#64, ()) m

private theorem sp1152 (w : BitVec 64) : region w Sha384.hmacSha384WorkBytes = (region w 640 ⋆
    region (w + 640#64) 64 ⋆ region (w + 704#64) 256 ⋆ region (w + 960#64) 128 ⋆
    region (w + 1088#64) 48 ⋆ region (w + 1136#64) 16) := by
  have s1 := @region_split_eq w 640 512 1152 rfl (by decide)
  have s2 := @region_split_eq (w + 640#64) 64 448 512 rfl (by decide)
  rw [bv_aa _ _ _ 704#64 rfl] at s2
  have s3 := @region_split_eq (w + 704#64) 256 192 448 rfl (by decide)
  rw [bv_aa _ _ _ 960#64 rfl] at s3
  have s4 := @region_split_eq (w + 960#64) 128 64 192 rfl (by decide)
  rw [bv_aa _ _ _ 1088#64 rfl] at s4
  have s5 := @region_split_eq (w + 1088#64) 48 16 64 rfl (by decide)
  rw [bv_aa _ _ _ 1136#64 rfl] at s5
  change region w 1152 = _
  rw [s1, s2, s3, s4, s5]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem bv64_and_not127 (x : BitVec 64) :
    x &&& ~~~127#64 = bv64 (128 * (x.toNat / 128)) := by
  have h127 : ∀ i : Fin 64, (127#64 : BitVec 64).getLsbD i.1 = decide (i.1 < 7) := by decide
  have hsh : x &&& ~~~127#64 = (x >>> (7 : Nat)) <<< (7 : Nat) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, hi64, decide_true, Bool.true_and, h127 ⟨i, hi64⟩]
    by_cases hi : i < 7
    · simp [hi]
    · simp [hi, show 7 + (i - 7) = i by omega]
  rw [hsh]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, bv64, BitVec.toNat_ofNat]
  simp only [show 2 ^ 7 = 128 from rfl, Nat.mul_comm]

private theorem m7_hm384Work (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (M7E Ψ ro).Has "hmac_sha384" (hm384WorkRoS ro) := by
  open Sha384 Sha512.Spec in
  let sb (fn : Fn) (S : Spec fn.as fn.rs)
      (h1 : fn ∈ boringSha384Fns := by dsimp only [boringSha384Fns]; mem_list)
      (h2 : SpecEntry.ofFn fn S ∈ boringSha384SpecTbl := by
        dsimp only [boringSha384SpecTbl]; mem_list) := m7_sb (Ψ := Ψ) (ro := ro) h1 h2
  have hK := sb Sha512.sha512InitKFn sha512InitKSpec
  have hIv := sb sha384InitIvFn sha384InitIvSpec
  have hXor := sb sha384XorPad128Fn sha384XorPad128Spec
  have hCw := sb Sha512.sha512CompressWFn sha512CompressWSpec
  have hFB := sb Sha512.sha512FinalizeTailFn sha512FinalizeTailSpec
  have hSt := sb sha384StoreBeFn sha384StoreBeSpec
  have hZr := sb sha384MemzeroFn sha384MemzeroSpec
  have hNK := m7_nk384 Ψ ro; have hBlk := m7_cb512 Ψ ro; have hFR := m7_ft512 Ψ ro
  refine m7_wp_hs hmacSha384Fn ?_
  rintro ⟨out, key, klen, msg, mlen, work, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, hmacSha384Fn, hm384WorkRoS] at hspec ⊢
  by_cases hok : klen.toNat < M512 ∧ mlen.toNat < M512
  · rw [ite_eq_left hok] at hspec
    rcases hspec with ⟨kbs, mbs, m0, R, R_extra, hklen, hmlen, hm0_out, hm, hfrK, hfrM, hQ⟩
    rcases sep_iff.mp hm with ⟨m_wr0, m_frame, rfl, hwf0, hm_wr0, hRm⟩
    have hRmOut : (region out 48 ⋆ (R ⋆ R_extra)) m_frame := by
      have h := sep_mono (fun _ heq => heq ▸ hm0_out) hRm; fperm h
    have hm0_reg : (region work 1152 ⋆ Eq m_frame) (m_wr0.union m_frame) :=
      sep_iff.mpr ⟨m_wr0, m_frame, rfl, hwf0, hm_wr0, rfl⟩
    have hkNb : (bv64 Sha512.maxMsgBytes).ule klen = false := by
      have h := hok.1; simp [BitVec.ule, bv64, M512, Sha512.maxMsgBytes] at h ⊢; omega
    have hmNb : (bv64 Sha512.maxMsgBytes).ule mlen = false := by
      have h := hok.2; simp [BitVec.ule, bv64, M512, Sha512.maxMsgBytes] at h ⊢; omega
    let k0 := Spec.hmacNormalizeKey384 kbs
    have hk0L : k0.length = 128 := Spec.hmacNormalizeKey384_length kbs
    have hspW := sp1152 work; have hm_sp := hm0_reg
    change (region work hmacSha384WorkBytes ⋆ Eq m_frame) _ at hm_sp
    rw [hspW] at hm_sp
    have h320 : region (work + 640) 320 = (region (work + 640#64) 64 ⋆ region (work + 704#64) 256)
        := by have h := @region_split_eq (work + 640#64) 64 256 320 rfl (by decide)
              rwa [bv_aa _ _ _ 704#64 rfl] at h
    have h256 : region (work + 704#64) 256 =
        (region (work + 704#64) 128 ⋆ region (work + 832#64) 128) := by
      have h := @region_split_eq (work + 704#64) 128 128 256 rfl (by decide)
      rwa [bv_aa _ _ _ 832#64 rfl] at h
    sym => fsteps; ftactic =>
    refine hcall hK ⟨_, by fperm hm_sp, ?_⟩; intro m1 hm1; sym => fsteps; ftactic =>
    have hm1_r : (region work 1152 ⋆ Eq m_frame) m1 := by
      rw [show (1152 : Nat) = hmacSha384WorkBytes from rfl, hspW]; fperm (arr64_k512 (by fperm hm1))
    have hfrK1 := fbr_st1 (Q1 := region (work + 1088#64) 48 ⋆ region (work + 1136#64) 16)
      hRm hm0_reg hm1_r hfrK
    refine hcall hNK ⟨kbs, _, hklen.symm, hklen ▸ hok.1,
      by dsimp only [Arg.val]; rw [h320]; fperm hm1, hfrK1, ?_⟩
    intro m2 hm2; dsimp only [Arg.val] at hm2; rw [h320, h256] at hm2
    refine hcall hXor ⟨k0, 0x36, _, by decide, hk0L, by fperm hm2, ?_⟩; intro m3 hm3
    refine hcall hIv ⟨_, by fperm hm3, ?_⟩; intro m4 hm4
    refine hcall hCw ⟨Spec.initState384, xorPad k0 0x36, _, by simp [xorPad, hk0L],
      by fperm hm4, ?_⟩; intro wws hwws m5 hm5; sym => fsteps; ftactic =>
    let sI := sha512Compress Spec.initState384 (Block512.ofBytesBE (xorPad k0 0x36))
    have hxp36L : (xorPad k0 0x36).length = 128 := by simp [xorPad, hk0L]
    have hm5_r : (region work 1152 ⋆ Eq m_frame) m5 := by
      change (region work hmacSha384WorkBytes ⋆ Eq m_frame) m5; rw [hspW, h256]
      have h2 := arr64_reg wws (n := 16) hwws (by decide)
        (by fperm (arr64_st512 sI (by fperm (arr64_k512 (by fperm hm5)))))
      have h3 := b2r (n := 128) hxp36L
        (by dsimp only [bytes] at h2; fperm h2 : (Eq ((xorPad k0 0x36).At _) ⋆ _) m5)
      fperm (b2r (n := 128) hk0L (by fperm h3 : (Eq (k0.At _) ⋆ _) m5))
    have hm5_w128 : (array64 (work + 640#64) sI.toList ⋆ array64 work k512Words ⋆
        region (work + 704#64) 128 ⋆ (bytes (work + 832#64) (xorPad k0 0x36) ⋆ bytes (work + 960#64)
        k0 ⋆ region (work + 1088#64) 48 ⋆ region (work + 1136#64) 16 ⋆ Eq m_frame)) m5 := by
      fperm (arr64_reg wws (n := 16) hwws (by decide) (by fperm hm5))
    have hfrM5 := fbr_st1 (Q1 := bytes (work + 832#64) (xorPad k0 0x36) ⋆ bytes (work + 960#64) k0 ⋆
      region (work + 1088#64) 48 ⋆ region (work + 1136#64) 16) hRm hm0_reg hm5_r hfrM
    have hnblk : (mlen >>> (7 : Nat)).toNat = mbs.length / 128 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hmlen]
    have hrem : (mlen &&& 127#64).toNat = mbs.length % 128 := by
      rw [BitVec.toNat_and, show (127#64 : BitVec 64).toNat = 127 from rfl, ← hmlen]
      exact Nat.and_two_pow_sub_one_eq_mod _ 7
    refine hcall hBlk ⟨sI, mbs, _,
      by dsimp only [Arg.val]; rw [show (7 : BitVec 64).toNat % 64 = 7 from rfl, hnblk]
         exact Nat.mul_div_le _ _,
      by have h := hok.2; simp [Sha512.maxMsgBytes] at h; omega, hm5_w128, hfrM5, ?_⟩
    intro m6 hm6; let s1 := sha512CompressBlocks (mbs.length / 128) sI mbs 0
    dsimp only [Arg.val] at hm6; rw [show (7 : BitVec 64).toNat % 64 = 7 from rfl, hnblk] at hm6
    sym => fsteps; ftactic =>
    have hm6_256 : (array64 (work + 640#64) s1.toList ⋆ array64 work k512Words ⋆
        region (work + 704#64) finalizeWorkBytes ⋆ (bytes (work + 960#64) k0 ⋆
          region (work + 1088#64) 48 ⋆ region (work + 1136#64) 16 ⋆ Eq m_frame)) m6 := by
      change (_ ⋆ _ ⋆ region (work + 704#64) 256 ⋆ _) m6; rw [h256]
      have h4 := b2r (n := 128) hxp36L
        (by dsimp only [bytes] at hm6; fperm hm6 : (Eq ((xorPad k0 0x36).At _) ⋆ _) m6)
      fperm [bytes] h4
    have hm6_r : (region work 1152 ⋆ Eq m_frame) m6 := by
      change (region work hmacSha384WorkBytes ⋆ Eq m_frame) m6; rw [hspW]
      have h1 := arr64_st512 s1 (by fperm (arr64_k512 (by fperm hm6_256)))
      fperm (b2r (n := 128) hk0L (by dsimp only [bytes] at h1; fperm h1 : (Eq (k0.At _) ⋆ _) m6))
    have hfrM6 := fbr_drop (off := 128 * (mbs.length / 128)) (Nat.mul_div_le _ _)
      (by have h := hok.2; simp [Sha512.maxMsgBytes] at h; omega)
      (fbr_st1 (Q1 := bytes (work + 960#64) k0 ⋆ region (work + 1088#64) 48 ⋆
        region (work + 1136#64) 16) hRm hm0_reg hm6_r hfrM)
    have hbv := bv64_and_not127 mlen; rw [← hmlen] at hbv; rw [← hbv] at hfrM6
    refine hcall hFR ⟨s1, mbs.drop (128 * (mbs.length / 128)), _,
      by dsimp only [Arg.val]; rw [show (127 : BitVec 64) = 127#64 from rfl, hrem, List.length_drop]
         omega, by rw [List.length_drop]; omega, hm6_256, hfrM6, ?_⟩; intro m7 hm7
    let stIn := sha512FinalizeTail s1 (mbs.drop (128 * (mbs.length / 128))) (mlen + 128#64).toNat
    refine hcall hSt ⟨stIn, _, by fperm hm7, ?_⟩; intro m8 hm8
    have hm8_sp : (region (work + 832#64) 128 ⋆ bytes (work + 960#64) k0 ⋆ region (work + 640#64) 64
        ⋆ region (work + 704#64) 128 ⋆ array64 work k512Words ⋆
          bytes (work + 1088#64) stIn.toBytesBE48 ⋆ region (work + 1136#64) 16 ⋆
          Eq m_frame) m8 := by
      have h1 := arr64_st512 stIn (by fperm hm8); dsimp only [Arg.val, finalizeWorkBytes] at h1
      rw [show (704 : BitVec 64) = 704#64 from rfl, h256] at h1; fperm h1
    refine hcall hXor ⟨k0, 0x5c, _, by decide, hk0L, by fperm hm8_sp, ?_⟩; intro m9 hm9
    refine hcall hIv ⟨_, by fperm hm9, ?_⟩; intro m10 hm10
    refine hcall hCw ⟨Spec.initState384, xorPad k0 0x5c, _, by simp [xorPad, hk0L],
      by fperm hm10, ?_⟩; intro wws2 hwws2 m11 hm11
    let sO := sha512Compress Spec.initState384 (Block512.ofBytesBE (xorPad k0 0x5c))
    have hxp5cL : (xorPad k0 0x5c).length = 128 := by simp [xorPad, hk0L]
    have hm11_256 : (array64 (work + 640#64) sO.toList ⋆ bytes (work + 1088#64) stIn.toBytesBE48 ⋆
        array64 work k512Words ⋆ region (work + 704#64) finalizeWorkBytes ⋆
          (bytes (work + 960#64) k0 ⋆ region (work + 1136#64) 16 ⋆ Eq m_frame)) m11 := by
      change (_ ⋆ _ ⋆ _ ⋆ region (work + 704#64) 256 ⋆ _) m11; rw [h256]
      have h1 := arr64_reg wws2 (n := 16) hwws2 (by decide) (by fperm hm11)
      have h2 := b2r (n := 128) hxp5cL
        (by dsimp only [bytes] at h1; fperm h1 : (Eq ((xorPad k0 0x5c).At _) ⋆ _) m11)
      fperm [bytes] h2
    refine hcall hFB ⟨sO, stIn.toBytesBE48, _,
      by dsimp only [Arg.val]; simp [Spec.State512.toBytesBE48_length],
      by simp [Spec.State512.toBytesBE48_length], hm11_256, ?_⟩; intro m12 hm12
    let stOut := sha512FinalizeTail sO stIn.toBytesBE48 176
    have hm12_out := sep_mono_r (fun _ h => h ▸ hRmOut)
      (by fperm hm12 : ((array64 (work + 640#64) stOut.toList ⋆
        bytes (work + 1088#64) stIn.toBytesBE48 ⋆ array64 work k512Words ⋆
        region (work + 704#64) finalizeWorkBytes ⋆ bytes (work + 960#64) k0 ⋆
        region (work + 1136#64) 16) ⋆ Eq m_frame) m12)
    refine hcall hSt ⟨stOut, _, by fperm hm12_out, ?_⟩; intro m13 hm13
    have hdigest : stOut.toBytesBE48 = Spec.hmacSha384 kbs mbs := by
      have htot : (mlen + 128#64).toNat = 128 + mbs.length := by
        rw [BitVec.toNat_add, ← hmlen, show (128#64 : BitVec 64).toNat = 128 from rfl,
          Nat.mod_eq_of_lt (by have h := hok.2; simp [Sha512.maxMsgBytes] at h; omega)]; omega
      have hi : stIn.toBytesBE48 = Spec.sha384 (xorPad k0 0x36 ++ mbs) := by
        simpa [stIn, s1, sI, htot, xorPad, hk0L, sha512CompressBlocks] using
          Spec.sha384Stream_eq (xorPad k0 0x36) mbs (by simp [xorPad, hk0L])
      have ho : stOut.toBytesBE48 = Spec.sha384 (xorPad k0 0x5c ++ stIn.toBytesBE48) := by
        simpa [stOut, sO, Spec.State512.toBytesBE48_length, xorPad, hk0L,
          sha512CompressBlocks] using
          Spec.sha384Stream_eq (xorPad k0 0x5c) stIn.toBytesBE48 (by simp [xorPad, hk0L])
      rw [ho, hi]; rfl
    rw [hdigest] at hm13
    have hm13_w : (region work 1152 ⋆ bytes out (Spec.hmacSha384 kbs mbs) ⋆ R ⋆ R_extra) m13 := by
      rw [show (1152 : Nat) = hmacSha384WorkBytes from rfl, hspW]
      have h1 := arr64_k512 (by fperm hm13); have hstOutL := state512_toList_length stOut
      generalize stOut.toList = outL at h1 hstOutL
      have h2 := arr64_reg outL (n := 8) hstOutL (by decide) (by fperm h1)
      have h3 := b2r hk0L (by dsimp only [bytes] at h2; fperm h2 : (Eq (k0.At _) ⋆ _) m13)
      have hdigL := Spec.State512.toBytesBE48_length stIn
      generalize stIn.toBytesBE48 = inDig at h3 hdigL
      fperm [bytes] (b2r hdigL (by fperm h3 : (Eq (inDig.At _) ⋆ _) m13))
    refine hcall hZr ⟨_, by fperm hm13_w, ?_⟩; intro m14 hm14; sym => fsteps; tactic => fperm hm14
  · rw [ite_eq_right hok] at hspec; sym => fsteps

/-! ## 2. Closed-Module Proof of `pm_hmac_hash` Against `pmHmacHashSpec ro` -/

private theorem fbr_of_br_stack {ro : RoState} {m mZ : Mem 64} {P_stk R_f : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8}
    (hbr : BytesReadable ro m p bs) (hmEq : (P_stk ⋆ Eq m) mZ)
    (hstkRo : ∀ ma, P_stk ma → ma.inter ro.mem = ∅) :
    FBR ro mZ (Eq m ⋆ R_f) p bs := by
  rcases hbr with ⟨R', hm'⟩ | ⟨hdisj, R_ro, hro⟩
  · refine Or.inl fun mr hmr => ?_
    rcases sep_iff.mp hmr with ⟨_, m2, rfl, hd, rfl, _⟩
    have h1 := sep_mono (fun _ heq => heq ▸ hm') (sep_iff.mpr ⟨m, m2, rfl, hd, rfl, rfl⟩)
    exact ⟨R' ⋆ Eq m2, by fperm h1⟩
  · refine Or.inr ⟨?_, R_ro, hro⟩
    rcases sep_iff.mp hmEq with ⟨ma, mb, rfl, _, hma, rfl⟩
    rw [eq_empty_iff_forall_not_mem]; intro k hk; rw [inter_eq, mem_inter_iff, union_eq,
      mem_union_iff] at hk
    rcases hk.1 with ha | hb
    · exact nmem_ie (hstkRo ma hma) ha hk.2
    · exact nmem_ie hdisj hb hk.2

/-- `ro`-aware `hmac_sha256` lift for `bssl_tls13_hkdf_expand_label` in `bsslTls13M7Env`. -/
public theorem bsslTls13M7Env_has_hmac256_ro (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (bsslTls13M7Env Ψ ro).Has "hmac_sha256" (Proofs.Ssl.Tls13Enc.hmacSha256RoSpec ro) := by
  rintro ⟨out, key, klen, msg, mlen, work, ⟨⟩⟩ m Q X hspec
  refine m7_hm256Work Ψ ro (out, key, klen, msg, mlen, work, ()) m Q X ?_
  dsimp only [hm256WorkRoS, Proofs.Ssl.Tls13Enc.hmacSha256RoSpec] at hspec ⊢
  split at hspec <;> rename_i hok
  · rw [ite_eq_left hok]
    rcases hspec with ⟨kbs, mbs, R, hklen, hmlen, hm, hfrK, hQ⟩
    obtain ⟨mWork, mRest, rfl, hd, hmW, hmR⟩ := sep_iff.mp (by fperm hm :
      (region work HmacHkdf.hmacWorkBytes ⋆ (region out 32 ⋆ (Eq (mbs.At msg) ⋆ R))) m)
    refine ⟨kbs, mbs, mRest, Eq (mbs.At msg) ⋆ R, emp, hklen, hmlen, hmR,
      by simpa [sep_emp] using sep_iff.mpr ⟨mWork, mRest, rfl, hd, hmW, rfl⟩,
      ?_, ?_, fun m' hm' => hQ m' (by fperm hm')⟩
    · rcases hfrK with hram | hro
      · refine Or.inl fun _ hmr => ?_
        rw [sep_emp] at hmr; subst hmr
        obtain ⟨mOut, mMsgR, rfl, hd1, _, hmMR⟩ := sep_iff.mp hmR
        obtain ⟨mMsg, mR, rfl, hd2, _, hR⟩ := sep_iff.mp hmMR
        obtain ⟨R', h2⟩ := hram mR hR
        exact ⟨R' ⋆ Eq mOut ⋆ Eq mMsg, by
          have h1 := sep_iff.mpr ⟨mOut, mMsg.union mR, rfl, hd1, rfl,
            sep_iff.mpr ⟨mMsg, mR, rfl, hd2, rfl, h2⟩⟩; fperm h1⟩
      · exact Or.inr hro
    · refine Or.inl fun _ hmr => ?_
      rw [sep_emp] at hmr; subst hmr
      exact ⟨region out 32 ⋆ R, by fperm hmR⟩
  · rw [ite_eq_right hok]; exact hspec

/-- `ro`-aware `hmac_sha384` lift for `bssl_tls13_hkdf_expand_label` in `bsslTls13M7Env`. -/
public theorem bsslTls13M7Env_has_hmac384_ro (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (bsslTls13M7Env Ψ ro).Has "hmac_sha384" (Proofs.Ssl.Tls13Enc.hmacSha384RoSpec ro) := by
  rintro ⟨out, key, klen, msg, mlen, work, ⟨⟩⟩ m Q X hspec
  refine m7_hm384Work Ψ ro (out, key, klen, msg, mlen, work, ()) m Q X ?_
  dsimp only [hm384WorkRoS, Proofs.Ssl.Tls13Enc.hmacSha384RoSpec] at hspec ⊢
  split at hspec <;> rename_i hok
  · rw [ite_eq_left hok]
    rcases hspec with ⟨kbs, mbs, R, hklen, hmlen, hm, hfrK, hQ⟩
    obtain ⟨mWork, mRest, rfl, hd, hmW, hmR⟩ := sep_iff.mp (by fperm hm :
      (region work Sha384.hmacSha384WorkBytes ⋆ (region out 48 ⋆ (Eq (mbs.At msg) ⋆ R))) m)
    refine ⟨kbs, mbs, mRest, Eq (mbs.At msg) ⋆ R, emp, hklen, hmlen, hmR,
      by simpa [sep_emp] using sep_iff.mpr ⟨mWork, mRest, rfl, hd, hmW, rfl⟩,
      ?_, ?_, fun m' hm' => hQ m' (by dsimp only [bytes] at hm'; fperm hm')⟩
    · rcases hfrK with hram | hro
      · refine Or.inl fun _ hmr => ?_
        rw [sep_emp] at hmr; subst hmr
        obtain ⟨mOut, mMsgR, rfl, hd1, _, hmMR⟩ := sep_iff.mp hmR
        obtain ⟨mMsg, mR, rfl, hd2, _, hR⟩ := sep_iff.mp hmMR
        obtain ⟨R', h2⟩ := hram mR hR
        exact ⟨R' ⋆ Eq mOut ⋆ Eq mMsg, by
          have h1 := sep_iff.mpr ⟨mOut, mMsg.union mR, rfl, hd1, rfl,
            sep_iff.mpr ⟨mMsg, mR, rfl, hd2, rfl, h2⟩⟩; fperm h1⟩
      · exact Or.inr hro
    · refine Or.inl fun _ hmr => ?_
      rw [sep_emp] at hmr; subst hmr
      exact ⟨region out 48 ⋆ R, by fperm hmR⟩
  · rw [ite_eq_right hok]; exact hspec

/-- Closed-module lift of `pm_hmac_hash` in `bsslTls13M7Env Ψ ro` against `pmHmacHashSpec ro`. -/
public theorem bsslTls13M7Env_has_pm_hmac_hash (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hMemzero : (bsslTls13M7Env Ψ ro).Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    (bsslTls13M7Env Ψ ro).Has "pm_hmac_hash" (pmHmacHashSpec ro) := by
  have hValid : (M7E Ψ ro).Has "pm_valid_cipher" pmValidCipherSpec :=
    bsslTls13M7Env_has_of_wp (g := Src.Ssl.Tls13PskMtls.pm_valid_cipher)
      (by have hm : Src.Ssl.Tls13PskMtls.pm_valid_cipher ∈ bssl_psk_prim_fns := by
            dsimp only [bssl_psk_prim_fns]; mem_list
          simp only [bsslTls13M7Fns, bsslM7C0ppFns, bssl_psk_mtls_all_fns, List.mem_append, hm,
            true_or, or_true])
      (pm_valid_cipher_wp ro (M7E Ψ ro) (Ψ ro))
  have hHmac256 := m7_hm256Work Ψ ro
  have hHmac384 := m7_hm384Work Ψ ro
  refine bsslTls13M7Env_has_of_wp (g := Src.Ssl.Tls13PskMtls.pm_hmac_hash)
    (by have hm : Src.Ssl.Tls13PskMtls.pm_hmac_hash ∈ bssl_psk_prim_fns := by
          dsimp only [bssl_psk_prim_fns]; mem_list
        simp only [bsslTls13M7Fns, bsslM7C0ppFns, bssl_psk_mtls_all_fns, List.mem_append, hm,
          true_or, or_true]) ?_
  rintro ⟨cid, keyPtr, dataPtr, dataLen, outPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [pmHmacHashSpec] at hPre
  change Func.wpRoInd ro (M7E Ψ ro) (Ψ ro) Src.Ssl.Tls13PskMtls.pm_hmac_hash_body _ m Q X
  unfold Func.wpRoInd Src.Ssl.Tls13PskMtls.pm_hmac_hash_body
  sym =>
    fsteps_nogrp; ftactic =>
      refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
      dsimp only [pmValidCipherSpec, vals, Arg.val]
      cases hcid : Spec.Ssl.Tls13Enc.cipherIdToCipher? cid with
      | none =>
        rw [hcid] at hPre; dsimp only at hPre
        rw [ite_eq_right (cipherIdToCipher?_none_ne hcid)]; sym => fsteps
      | some c =>
        rw [hcid] at hPre; dsimp only at hPre
        have hcases := cipherIdToCipher?_some_cases hcid
        have hval : cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 := by
          rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        rw [ite_eq_left hval]
        by_cases hbad : keyPtr = 0#64 ∨ dataPtr = 0#64 ∨ outPtr = 0#64
        · rw [ite_eq_left hbad] at hPre
          rcases hbad with rfl | rfl | rfl
          · sym => fsteps
          · by_cases hk : keyPtr = 0#64 <;> (try subst hk) <;> sym => fsteps
          · by_cases hk : keyPtr = 0#64 <;> (try subst hk) <;>
            by_cases hd : dataPtr = 0#64 <;> (try subst hd) <;> sym => fsteps
        · rw [ite_eq_right hbad] at hPre
          rcases not_or.mp hbad with ⟨hkeyNz, hr1⟩
          rcases not_or.mp hr1 with ⟨hdataNz, houtNz⟩
          rcases hPre with ⟨keyBs, dataBs, R, hkeyL, hdataL, hdataLt, hm0, hbrKey, hbrData, hQ⟩
          sym =>
            fsteps_nogrp; ftactic =>
              rename_i pWs bsWs _ hbsWs hroWs mWs hmWs dWs hdWs
              have hwsRo : ∀ ma, region pWs 1152 ma → ma.inter ro.mem = ∅ := by
                rintro ma ⟨b, hb, rfl⟩
                exact bytes_inter_ro_same_len hroWs (by omega)
              refine wpRoInd_zero_init_eq (by decide) hbsWs hmWs fun mZ hmZ => ?_
              have hregZ : (region pWs 1152 ⋆ Eq m) mZ :=
                bytes_At_to_region (n := 1152) List.length_replicate (by fperm hmZ)
              have hfrOf : ∀ {p : BitVec 64} {bs : List UInt8} {R_x : Mem 64 → Prop},
                  BytesReadable ro m p bs →
                  FBR ro mZ (Eq m ⋆ R_x) p bs := fun {p} {bs} {R_x} hbr =>
                fbr_of_br_stack hbr hregZ hwsRo
              refine FC.Head.wpRoInd_join_group
                (fun (xs : Tup Val [i64]) m_in =>
                  xs.fst = 1#64 ∧
                  (Eq ((c.hash.hmac keyBs dataBs).At outPtr) ⋆ region pWs 1152 ⋆ R) m_in) ?_ ?_
              · rintro _ ⟨rcArg, ⟨⟩⟩ m_in ⟨rfl, hm_in⟩
                sym =>
                  fsteps_nogrp; ftactic =>
                    refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                    dsimp only [bsslMemzeroU8Spec, vals, Arg.val]; rw [add_sext0]
                    refine ⟨Eq ((c.hash.hmac keyBs dataBs).At outPtr) ⋆ R,
                      by fperm hm_in, fun mFin hmFin => ?_⟩
                    have hregFin := bytes_At_to_region (n := 1152) List.length_replicate hmFin
                    obtain ⟨mf, hmf, hRf⟩ := pop_stack_1 hregFin
                    sym => fsteps; tactic => exact ⟨mf, hmf, hQ mf hRf⟩
              · intro J hJ
                rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · sym =>
                    fsteps_nogrp; ftactic =>
                      refine FC.Head.head_wpRoInd_call rfl (hHmac256 _ _ _ _ ?_)
                      dsimp only [hm256WorkRoS, vals, Arg.val]
                      have hdataLt256 : dataLen.toNat < HmacHkdf.maxMsgBytes := by
                        rw [← hdataL]; exact hdataLt
                      rw [ite_eq_left ⟨by decide, hdataLt256⟩, add_sext0]
                      have hsp : (region pWs 576 ⋆ (Eq m ⋆ region (pWs + 576#64) 576)) mZ := by
                        rw [RegionBytes.region_split_eq (a := pWs) (n1 := 576) (n2 := 576) rfl
                          (by decide)] at hregZ
                        fperm hregZ
                      refine ⟨keyBs, dataBs, m, R, region (pWs + 576#64) 576,
                        by rw [hkeyL]; rfl, hdataL.symm, hm0, hsp, hfrOf hbrKey, hfrOf hbrData,
                        fun m1 hm1 => ?_⟩
                      have hm1_w : (Eq ((Tls13Hash.sha256.hmac keyBs dataBs).At outPtr) ⋆
                          region pWs 1152 ⋆ R) m1 := by
                        have h1 := bytes_At_to_region (n := 576) List.length_replicate
                          (by fperm hm1 : (Eq ((List.replicate 576 0).At pWs) ⋆ _) m1)
                        rw [RegionBytes.region_split_eq (a := pWs) (n1 := 576) (n2 := 576) rfl
                          (by decide)]
                        fperm h1
                      sym => fsteps; tactic => exact ⟨rfl, hm1_w⟩
                · sym =>
                    fsteps_nogrp; ftactic =>
                      refine FC.Head.head_wpRoInd_call rfl (hHmac384 _ _ _ _ ?_)
                      dsimp only [hm384WorkRoS, vals, Arg.val]
                      have hdataLt384 : dataLen.toNat < Sha512.maxMsgBytes := by
                        have h1 : dataLen.toNat < 2 ^ 56 := by rw [← hdataL]; exact hdataLt
                        have h2 : 2 ^ 56 ≤ Sha512.maxMsgBytes := by decide
                        omega
                      rw [ite_eq_left ⟨by decide, hdataLt384⟩, add_sext0]
                      refine ⟨keyBs, dataBs, m, R, emp, hkeyL, hdataL, hm0,
                        by fperm hregZ, hfrOf hbrKey, hfrOf hbrData, fun m1 hm1 => ?_⟩
                      have hm1_w : (Eq ((Tls13Hash.sha384.hmac keyBs dataBs).At outPtr) ⋆
                          region pWs 1152 ⋆ R) m1 := by
                        dsimp only [bytes, Sha384.hmacSha384WorkBytes] at hm1
                        have h1 := bytes_At_to_region (n := 1152) List.length_replicate
                          (by fperm hm1 : (Eq ((List.replicate 1152 0).At pWs) ⋆ _) m1)
                        fperm h1
                      sym => fsteps; tactic => exact ⟨rfl, hm1_w⟩
                · sym =>
                    fsteps_nogrp; ftactic =>
                      refine FC.Head.head_wpRoInd_call rfl (hHmac256 _ _ _ _ ?_)
                      dsimp only [hm256WorkRoS, vals, Arg.val]
                      have hdataLt256 : dataLen.toNat < HmacHkdf.maxMsgBytes := by
                        rw [← hdataL]; exact hdataLt
                      rw [ite_eq_left ⟨by decide, hdataLt256⟩, add_sext0]
                      have hsp : (region pWs 576 ⋆ (Eq m ⋆ region (pWs + 576#64) 576)) mZ := by
                        rw [RegionBytes.region_split_eq (a := pWs) (n1 := 576) (n2 := 576) rfl
                          (by decide)] at hregZ
                        fperm hregZ
                      refine ⟨keyBs, dataBs, m, R, region (pWs + 576#64) 576,
                        by rw [hkeyL]; rfl, hdataL.symm, hm0, hsp, hfrOf hbrKey, hfrOf hbrData,
                        fun m1 hm1 => ?_⟩
                      have hm1_w : (Eq ((Tls13Hash.sha256.hmac keyBs dataBs).At outPtr) ⋆
                          region pWs 1152 ⋆ R) m1 := by
                        have h1 := bytes_At_to_region (n := 576) List.length_replicate
                          (by fperm hm1 : (Eq ((List.replicate 576 0).At pWs) ⋆ _) m1)
                        rw [RegionBytes.region_split_eq (a := pWs) (n1 := 576) (n2 := 576) rfl
                          (by decide)]
                        fperm h1
                      sym => fsteps; tactic => exact ⟨rfl, hm1_w⟩

/-! ## 3. Closed-Module `bssl_hs_hkdf_extract` Lift in `bsslTls13M7Env` -/

private abbrev z8b := Int.toBytes 8 (0#64).toInt

private def hk256WorkRoS (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outWs, outLen, secret, slen, salt, saltLen, ()) m Q _ =>
    if saltLen.toNat < HmacHkdf.maxMsgBytes ∧ slen.toNat < HmacHkdf.maxMsgBytes then
      ∃ (secBs saltBs : List UInt8) (m0 : Mem 64) (R_ext : Mem 64 → Prop),
        slen.toNat = secBs.length ∧ saltLen.toNat = saltBs.length ∧
        (region outWs HmacHkdf.hkdfExtractOutlenWsBytes ⋆
          (if outLen = 0#64 then emp else region outLen 8) ⋆ (Eq m0 ⋆ R_ext)) m ∧
        FBR ro m (Eq m0 ⋆ R_ext) secret secBs ∧ FBR ro m (Eq m0 ⋆ R_ext) salt saltBs ∧
        ∀ m', (Eq ((Tls13Hash.sha256.hkdfExtract saltBs secBs).At outWs) ⋆
          Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (outWs + 32#64)) ⋆
          (if outLen = 0#64 then emp else cell (t := i64) outLen 32#64) ⋆
          (Eq m0 ⋆ R_ext)) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

private def hk384WorkRoS (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outWs, outLen, secret, slen, salt, saltLen, ()) m Q _ =>
    if saltLen.toNat < M512 ∧ slen.toNat < M512 then
      ∃ (secBs saltBs : List UInt8) (m0 : Mem 64) (R_ext : Mem 64 → Prop),
        secBs.length = slen.toNat ∧ saltBs.length = saltLen.toNat ∧
        (region outWs (48 + Sha384.hmacSha384WorkBytes) ⋆
          (if outLen = 0#64 then emp else region outLen 8) ⋆ (Eq m0 ⋆ R_ext)) m ∧
        FBR ro m (Eq m0 ⋆ R_ext) secret secBs ∧ FBR ro m (Eq m0 ⋆ R_ext) salt saltBs ∧
        ∀ m', (Eq ((Tls13Hash.sha384.hkdfExtract saltBs secBs).At outWs) ⋆
          Eq ((List.replicate Sha384.hmacSha384WorkBytes 0).At (outWs + 48#64)) ⋆
          (if outLen = 0#64 then emp else cell (t := i64) outLen 48#64) ⋆
          (Eq m0 ⋆ R_ext)) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

private theorem fbr_add_r {ro : RoState} {m : Mem 64} {P R : Mem 64 → Prop} {p : BitVec 64}
    {bs : List UInt8} (h : FBR ro m R p bs) : FBR ro m (R ⋆ P) p bs :=
  h.elim (fun hram => Or.inl fun _ hmr => by
      rcases sep_iff.mp hmr with ⟨m1, m2, rfl, hd, hm1, _⟩; obtain ⟨R', h2⟩ := hram m1 hm1
      exact ⟨R' ⋆ Eq m2, by have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h2, rfl⟩; fperm h0⟩) Or.inr

private theorem m7_hk256 (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (M7E Ψ ro).Has "hkdf_extract_sha256_bssl_outlen" (hk256WorkRoS ro) := by
  refine m7_wp_hs HmacHkdf.hkdfExtractBsslOutlenFn ?_
  rintro ⟨outWs, outLen, secret, slen, salt, saltLen, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, HmacHkdf.hkdfExtractBsslOutlenFn, HmacHkdf.hkdfExtractBsslOutlenBody,
    hk256WorkRoS] at hspec ⊢
  sym => fsteps; ftactic =>
  by_cases hok : saltLen.toNat < HmacHkdf.maxMsgBytes ∧ slen.toNat < HmacHkdf.maxMsgBytes
  · rw [ite_eq_left hok] at hspec
    rcases hspec with ⟨secBs, saltBs, m0, R_ext, hslen, hsaltL, hm, hfrS, hfrK, hQ⟩
    dsimp only [HmacHkdf.hkdfExtractOutlenWsBytes] at hm
    rw [@region_split_eq outWs 32 HmacHkdf.hmacWorkBytes (32 + HmacHkdf.hmacWorkBytes) rfl
      (by decide)] at hm
    obtain ⟨mOut, mRest, rfl, hdisj, hmOut, hmRest⟩ := sep_iff.mp (by fperm hm :
      (region outWs 32 ⋆ (region (outWs + 32#64) HmacHkdf.hmacWorkBytes ⋆
        ((if outLen = 0#64 then emp else region outLen 8) ⋆ (Eq m0 ⋆ R_ext)))) m)
    obtain ⟨mWork, mFr, rfl, hdisj2, hmWork, hmFr⟩ := sep_iff.mp hmRest
    have hmSplit : (region (outWs + 32#64) HmacHkdf.hmacWorkBytes ⋆
        (Eq mOut ⋆ ((if outLen = 0#64 then emp else region outLen 8) ⋆ (Eq m0 ⋆ R_ext))))
        (mOut.union (mWork.union mFr)) := by
      have h1 := sep_iff.mpr ⟨mOut, mWork.union mFr, rfl, hdisj, rfl,
        sep_iff.mpr ⟨mWork, mFr, rfl, hdisj2, hmWork, hmFr⟩⟩
      fperm h1
    have hfrShift : ∀ {p : BitVec 64} {bs : List UInt8},
        FBR ro (mOut.union (mWork.union mFr)) (Eq m0 ⋆ R_ext) p bs →
        FBR ro (mOut.union (mWork.union mFr))
          (Eq mOut ⋆ ((if outLen = 0#64 then emp else region outLen 8) ⋆ (Eq m0 ⋆ R_ext)))
          p bs := fun hfr => by
      rcases hfr with hram | hro
      · exact Or.inl fun _ hmr => by
          rcases sep_iff.mp hmr with ⟨a, b, rfl, hd1, _, hb⟩
          rcases sep_iff.mp hb with ⟨c, d, rfl, hd2, _, hd⟩
          obtain ⟨R', h2⟩ := hram d hd
          exact ⟨R' ⋆ Eq a ⋆ Eq c, by
            have h1 := sep_iff.mpr ⟨a, c.union d, rfl, hd1, rfl,
              sep_iff.mpr ⟨c, d, rfl, hd2, rfl, h2⟩⟩; fperm h1⟩
      · exact Or.inr hro
    refine hcall (m7_hm256Work Ψ ro) ?_; dsimp only [hm256WorkRoS, vals, Arg.val]
    rw [ite_eq_left hok]
    refine ⟨saltBs, secBs, mOut, emp,
      (if outLen = 0#64 then emp else region outLen 8) ⋆ (Eq m0 ⋆ R_ext),
      hsaltL, hslen, by simpa [sep_emp] using hmOut, hmSplit, hfrShift hfrK, hfrShift hfrS, ?_⟩
    intro m1 hm1; rw [← HmacHkdf.hkdfExtract_eq_hmacSha256 saltBs secBs] at hm1
    by_cases h0 : outLen = 0#64
    · simp only [h0, ↓reduceIte] at hm1 hQ ⊢; sym => fsteps; tactic => fperm hm1
    · simp only [h0, ↓reduceIte] at hm1 hQ ⊢
      sym => fsteps; tactic => (rw [cell_i64_eq]; fperm [bytes, cell64])
  · rw [ite_eq_right hok] at hspec; refine hcall (m7_hm256Work Ψ ro) ?_
    dsimp only [hm256WorkRoS, vals, Arg.val]; rw [ite_eq_right hok]; sym => fsteps

private theorem m7_hk384 (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (M7E Ψ ro).Has "bssl_hkdf_extract_sha384" (hk384WorkRoS ro) := by
  refine m7_wp_hs Sha384.bsslHkdfExtractSha384Fn ?_
  rintro ⟨outWs, outLen, secret, slen, salt, saltLen, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, Sha384.bsslHkdfExtractSha384Fn, hk384WorkRoS] at hspec ⊢
  sym => fsteps; ftactic =>
  by_cases hok : saltLen.toNat < M512 ∧ slen.toNat < M512
  · rw [ite_eq_left hok] at hspec
    rcases hspec with ⟨secBs, saltBs, m0, R_ext, hslen, hsaltL, hm, hfrS, hfrK, hQ⟩
    rw [@region_split_eq outWs 48 Sha384.hmacSha384WorkBytes (48 + Sha384.hmacSha384WorkBytes) rfl
      (by decide)] at hm
    obtain ⟨mOut, mRest, rfl, hdisj, hmOut, hmRest⟩ := sep_iff.mp (by fperm hm :
      (region outWs 48 ⋆ (region (outWs + 48#64) Sha384.hmacSha384WorkBytes ⋆
        ((if outLen = 0#64 then emp else region outLen 8) ⋆ (Eq m0 ⋆ R_ext)))) m)
    obtain ⟨mWork, mFr, rfl, hdisj2, hmWork, hmFr⟩ := sep_iff.mp hmRest
    have hmSplit : (region (outWs + 48#64) Sha384.hmacSha384WorkBytes ⋆
        (Eq mOut ⋆ ((if outLen = 0#64 then emp else region outLen 8) ⋆ (Eq m0 ⋆ R_ext))))
        (mOut.union (mWork.union mFr)) := by
      have h1 := sep_iff.mpr ⟨mOut, mWork.union mFr, rfl, hdisj, rfl,
        sep_iff.mpr ⟨mWork, mFr, rfl, hdisj2, hmWork, hmFr⟩⟩
      fperm h1
    have hfrShift : ∀ {p : BitVec 64} {bs : List UInt8},
        FBR ro (mOut.union (mWork.union mFr)) (Eq m0 ⋆ R_ext) p bs →
        FBR ro (mOut.union (mWork.union mFr))
          (Eq mOut ⋆ ((if outLen = 0#64 then emp else region outLen 8) ⋆ (Eq m0 ⋆ R_ext)))
          p bs := fun hfr => by
      rcases hfr with hram | hro
      · exact Or.inl fun _ hmr => by
          rcases sep_iff.mp hmr with ⟨a, b, rfl, hd1, _, hb⟩
          rcases sep_iff.mp hb with ⟨c, d, rfl, hd2, _, hd⟩
          obtain ⟨R', h2⟩ := hram d hd
          exact ⟨R' ⋆ Eq a ⋆ Eq c, by
            have h1 := sep_iff.mpr ⟨a, c.union d, rfl, hd1, rfl,
              sep_iff.mpr ⟨c, d, rfl, hd2, rfl, h2⟩⟩; fperm h1⟩
      · exact Or.inr hro
    refine hcall (m7_hm384Work Ψ ro) ?_; dsimp only [hm384WorkRoS, vals, Arg.val]
    rw [ite_eq_left hok]
    refine ⟨saltBs, secBs, mOut, emp,
      (if outLen = 0#64 then emp else region outLen 8) ⋆ (Eq m0 ⋆ R_ext),
      hsaltL, hslen, by simpa [sep_emp] using hmOut, hmSplit, hfrShift hfrK, hfrShift hfrS, ?_⟩
    intro m1 hm1; dsimp only [bytes] at hm1
    rw [← Sha384.Spec.hkdfExtractSha384_eq_hmacSha384 saltBs secBs] at hm1
    by_cases h0 : outLen = 0#64
    · simp only [h0, ↓reduceIte] at hm1 hQ ⊢; sym => fsteps; tactic => fperm hm1
    · simp only [h0, ↓reduceIte] at hm1 hQ ⊢
      sym => fsteps; tactic => (rw [cell_i64_eq]; fperm [bytes, cell64])
  · rw [ite_eq_right hok] at hspec; refine hcall (m7_hm384Work Ψ ro) ?_
    dsimp only [hm384WorkRoS, vals, Arg.val]; rw [ite_eq_right hok]; sym => fsteps

private theorem fbr_eq_ext {ro : RoState} {m m_all : Mem 64} {P_wr R_ext : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (hm : (P_wr ⋆ (Eq m ⋆ R_ext)) m_all)
    (hA_ro : ∀ ma, (P_wr ⋆ R_ext) ma → ma.inter ro.mem = ∅) (hr : BytesReadable ro m p bs) :
    FBR ro m_all (Eq m ⋆ R_ext) p bs := by
  rcases hr with ⟨R', hm'⟩ | ⟨hd, R_ro, hro⟩
  · exact Or.inl fun _ hmr => ⟨R_ext ⋆ R', by
      have h1 := sep_mono (fun _ h => h ▸ hm') hmr; fperm h1⟩
  · exact Or.inr ⟨inter_ro_empty_of_sep hd (by fperm hm : (Eq m ⋆ (P_wr ⋆ R_ext)) m_all) hA_ro,
      R_ro, hro⟩

private theorem mz_step_m7 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty} {Q : Post rs}
    {X : XPost} {m : Mem 64} {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs} (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hn : (bv64 n).toNat = n) (hm : (region p n ⋆ R) m)
    (hk : ∀ mw, (region p n ⋆ R) mw → wpRoInd ro Γ Ψ Q X (k ()) mw) :
    wpRoInd ro Γ Ψ Q X (.call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
      (Arg.var p, Arg.imm (bv64 n), ()) k) m := by
  refine hcall hMz ?_; dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨R, by rw [hn]; exact hm, fun mw hmw => ?_⟩
  rw [hn] at hmw; exact hk mw (b2r List.length_replicate hmw)

private theorem hk_pre_m7 {ro : RoState} {p p_1 : BitVec 64} {m m_st : Mem 64} {n : Nat}
    (hn : n ≤ 1200) (hm_ol' : (Eq m ⋆ region p 1200 ⋆ bytes p_1 z8b) m_st)
    (hst_ro : ∀ ma, (region p 1200 ⋆ region p_1 8) ma → ma.inter ro.mem = ∅) :
    let P_wr := region p n ⋆ (if p_1 = 0#64 then emp else region p_1 8)
    let R_ext := region (p + bv64 n) (1200 - n) ⋆ (if p_1 = 0#64 then bytes p_1 z8b else emp)
    (P_wr ⋆ (Eq m ⋆ R_ext)) m_st ∧ ∀ ma, (P_wr ⋆ R_ext) ma → ma.inter ro.mem = ∅ := by
  have hsp : region p 1200 = (region p n ⋆ region (p + bv64 n) (1200 - n)) :=
    FC.RegionBytes.region_split_eq (by omega) (by decide)
  refine ⟨?_, fun ma hma => ?_⟩
  · rw [hsp] at hm_ol'; by_cases hp1 : p_1 = 0#64
    · simp only [hp1, ↓reduceIte]; subst hp1; fperm hm_ol'
    · simp only [hp1, ↓reduceIte]; have h1 := b2r (Int.toBytes_length 8 (0#64).toInt)
        (by fperm hm_ol' : (bytes p_1 z8b ⋆ _) m_st); fperm h1
  · refine hst_ro ma ?_; rw [hsp]; by_cases hp1 : p_1 = 0#64
    · simp only [hp1, ↓reduceIte] at hma; subst hp1
      have h1 := b2r (Int.toBytes_length 8 (0#64).toInt) (by fperm hma : (bytes 0#64 z8b ⋆ _) ma)
      fperm h1
    · simp only [hp1, ↓reduceIte] at hma; fperm hma

/-- Closed-module lift of `bssl_hs_hkdf_extract` in `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_hs_hkdf_extract (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hCp : (bsslTls13M7Env Ψ ro).Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hZr : (bsslTls13M7Env Ψ ro).Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hValid : (bsslTls13M7Env Ψ ro).Has "ks_valid_cipher" Spec.Ssl.Tls13Enc.ksValidCipherSpec) :
    (bsslTls13M7Env Ψ ro).Has "bssl_hs_hkdf_extract"
      (Spec.Ssl.Tls13Enc.bsslHsHkdfExtractSpec ro) := by
  have hExt256 := m7_hk256 Ψ ro; have hExt384 := m7_hk384 Ψ ro
  refine bsslTls13M7Env_has_of_wp (g := Src.Ssl.Tls13Enc.bssl_hs_hkdf_extract)
    (by have hm : Src.Ssl.Tls13Enc.bssl_hs_hkdf_extract ∈ Src.Ssl.Tls13Enc.bssl_hs_prim_fns := by
          dsimp only [Src.Ssl.Tls13Enc.bssl_hs_prim_fns]; mem_list
        simp only [bsslTls13M7Fns, bsslM7C0ppFns, Src.Full.bssl_hs_prim_fns, List.mem_append, hm,
          true_or, or_true]) ?_
  rintro ⟨cid, outPtr, secPtr, secLen, saltPtr, saltLen, ⟨⟩⟩ m Q X hspec; change Post [i32] at Q
  change Func.wpRoInd ro (M7E Ψ ro) (Ψ ro) Src.Ssl.Tls13Enc.bssl_hs_hkdf_extract_body _ m Q X
  dsimp only [Spec.Ssl.Tls13Enc.bsslHsHkdfExtractSpec, Func.wpRoInd] at hspec ⊢
  unfold Src.Ssl.Tls13Enc.bssl_hs_hkdf_extract_body
  cases hcid : Spec.Ssl.Tls13Enc.cipherIdToCipher? cid with
  | none =>
    rw [hcid] at hspec; dsimp only at hspec
    have hbad : ¬ (cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16) := fun hor => by
      obtain ⟨_, hc⟩ := (Proofs.Ssl.Tls13Enc.cipherIdToCipher?_eq_some_iff cid).mpr hor
      rw [hcid] at hc; cases hc
    sym =>
      fsteps; ftactic =>
        refine hcall hValid ?_; dsimp only [Spec.Ssl.Tls13Enc.ksValidCipherSpec, vals, Arg.val]
        simp only [hbad, ↓reduceIte]
      fsteps
  | some c =>
    rw [hcid] at hspec; dsimp only at hspec
    have hgood := (Proofs.Ssl.Tls13Enc.cipherIdToCipher?_eq_some_iff cid).mp ⟨c, hcid⟩
    have hlen48 : (cid = 0x1302#16) ↔ c.hash = .sha384 := by
      rcases Proofs.Ssl.Tls13Enc.cipherIdToCipher?_cases hcid with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    sym =>
      fsteps; ftactic =>
        refine hcall hValid ?_; dsimp only [Spec.Ssl.Tls13Enc.ksValidCipherSpec, vals, Arg.val]
        simp only [hgood, ↓reduceIte]
      fsteps_nogrp; ftactic =>
    rename_i p bs _ hbs hro_ws m_ws hm_ws done hdone
    have hws_ro : ∀ ma, region p 1200 ma → ma.inter ro.mem = ∅ := fun _ ⟨_, _, h0⟩ =>
      h0 ▸ bytes_inter_ro_same_len hro_ws (by omega)
    refine wpRoInd_zero_init_eq (by decide) hbs hm_ws ?_; intro m_z hm_z
    refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩ ?_
    intro p_1 bs_1 _ hbs_1 hro_ol m_ol hm_ol done_1 hdone_1
    have hm_ol_cell : (cell (t := i64) p_1 (BitVec.ofInt 64 (Int.ofBytes bs_1)) ⋆ Eq m_z) m_ol :=
      sep_mono (fun _ h => by
        rw [cell_i64_eq]; unfold cell64; rw [toBytes_ofInt_ofBytes 64 8 rfl hbs_1]; exact h)
        (by dsimp only [bytes] at hm_ol; fperm hm_ol)
    obtain ⟨hst_ol, hm_st⟩ := store_cell (t := i64) 0#64 (by decide) hm_ol_cell
    refine ⟨hst_ol, ?_⟩; let m_st := storeMem m_ol i64 p_1 0#64
    have hm_st_eq : (Eq m_z ⋆ bytes p_1 z8b) m_st := by
      rw [show cell (t := i64) p_1 0#64 = bytes p_1 z8b by
        rw [cell_i64_eq]; rfl] at hm_st; fperm hm_st
    have hol_ro : ∀ ma, region p_1 8 ma → ma.inter ro.mem = ∅ := fun _ ⟨_, _, h0⟩ =>
      h0 ▸ bytes_inter_ro_same_len hro_ol (by omega)
    have hm_ol' : (Eq m ⋆ region p 1200 ⋆ bytes p_1 z8b) m_st := by
      fperm (sep_mono (fun _ heq => heq ▸ b2r (n := 1200) List.length_replicate
        (by fperm hm_z : (Eq ((List.replicate 1200 0).At p) ⋆ Eq m) m_z)) hm_st_eq)
    have hst_ro_all : ∀ ma, (region p 1200 ⋆ region p_1 8) ma → ma.inter ro.mem = ∅ := fun _ h => by
      rcases sep_iff.mp h with ⟨a, b, rfl, hd, ha, hb⟩
      exact inter_ro_empty_of_sep (hws_ro a ha) (sep_iff.mpr ⟨a, b, rfl, hd, rfl, hb⟩) hol_ro
    let zeroExpr (ok : BitVec 64) : Expr Val Cont [i32] :=
      .let_ ⟨OpCode.sext 32 64, (Arg.imm 0#32, ())⟩ fun a0 => .let_ ⟨OpCode.add i64, (Arg.var p,
      Arg.var a0.fst, ())⟩ fun a1 => .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
      (Arg.var a1.fst, Arg.imm 1200#64, ()) fun _ => .let_ ⟨OpCode.trunc 64 32, (Arg.var ok, ())⟩
      fun r32 => .jump done_1 (Arg.var r32.fst, ())
    let tailExpr (ok : BitVec 64) (hlen : Nat) : Expr Val Cont [i32] :=
      .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => zeroExpr ok) Blocks.nil) fun Js =>
      .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var ok, Arg.imm 1#64, ())⟩ fun eq1 => .jnz
      (Arg.var eq1.fst) (.let_ ⟨OpCode.sext 32 64, (Arg.imm 0#32, ())⟩ fun b0 => .let_ ⟨OpCode.add
      i64, (Arg.var p, Arg.var b0.fst, ())⟩ fun b1 => .call "bssl_memcpy_u8" (as := [i64, i64, i64])
      (bs := []) (Arg.var outPtr, Arg.var b1.fst, Arg.var (bv64 hlen), ()) fun _ => .jump Js.fst ())
      (.jump Js.fst ())
    let Q_st : Post [i32] := fun r mo => ∃ m', (Eq m' ⋆ region p_1 8) mo ∧
      (fun r mo => ∃ m', (Eq m' ⋆ region p 1200) mo ∧ Q r m') r m'
    let X_st : XPost := fun g cs xs mo => ((X g cs xs ⋆ region p 1200) ⋆ region p_1 8) mo
    have zero_and_pop : ∀ (ok : BitVec 64) m2 (P_fin : Mem 64 → Prop), (region p 1200 ⋆ (P_fin ⋆
        region p_1 8)) m2 → (∀ mf, P_fin mf → Q (ok.setWidth 32, ()) mf) → wpRoInd (rs := [i32]) ro
        (M7E Ψ ro) (Ψ ro) Q_st X_st (zeroExpr ok) m2 := fun ok m2 P_fin hm2 hQf => by
      dsimp only [zeroExpr]; sym => fsteps; ftactic =>
      refine mz_step_m7 (n := 1200) hZr rfl
        (by rw [bv64_signExtend_zero, BitVec.add_zero]; exact hm2) ?_
      intro m3 hm3; rw [bv64_signExtend_zero, BitVec.add_zero] at hm3
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1]
      obtain ⟨m4, h4, hR4⟩ := pop_stack_1 (by fperm hm3 : (region p_1 8 ⋆ _) m3)
      obtain ⟨m5, h5, hR5⟩ := pop_stack_1 hR4
      exact hdone_1 (ok.setWidth 32, ()) m3 ⟨m4, h4, by
        dsimp only [wpRoInd, vals, Arg.val]; exact hdone _ m4 ⟨m5, h5, hQf m5 hR5⟩⟩
    have hTailOk : ∀ (hlen wlen : Nat) (prk : List UInt8) R m1, prk.length = hlen →
        hlen + wlen ≤ 1200 → hlen = c.hash.digestLen →
        (Eq (prk.At p) ⋆ Eq ((List.replicate wlen 0).At (p + bv64 hlen)) ⋆
          (if p_1 = 0#64 then emp else cell (t := i64) p_1 (bv64 hlen)) ⋆
          region (p + bv64 (hlen + wlen)) (1200 - (hlen + wlen)) ⋆
          (if p_1 = 0#64 then bytes p_1 z8b else emp) ⋆ region outPtr hlen ⋆ R) m1 →
        (∀ mf, (Eq (prk.At outPtr) ⋆ R) mf → Q (1#32, ()) mf) →
        wpRoInd (rs := [i32]) ro (M7E Ψ ro) (Ψ ro) Q_st X_st (tailExpr 1#64 hlen) m1 :=
      fun hlen wlen prk R m1 hprkL hsum _ hm1 hQ => by
        have hlen_to : (bv64 hlen).toNat = hlen := by
          rw [bv64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        dsimp only [tailExpr]; sym => fsteps; ftactic =>
        refine hcall hCp ?_; dsimp only [bsslMemcpyU8Spec, vals, Arg.val]; right; right
        let R_cp := Eq (prk.At p) ⋆ Eq ((List.replicate wlen 0).At (p + bv64 hlen)) ⋆
          (if p_1 = 0#64 then emp else cell (t := i64) p_1 (bv64 hlen)) ⋆
          region (p + bv64 (hlen + wlen)) (1200 - (hlen + wlen)) ⋆
          (if p_1 = 0#64 then bytes p_1 z8b else emp) ⋆ R
        refine ⟨prk, R_cp, by rw [hlen_to]; exact hprkL,
          by rw [hlen_to]; dsimp only [R_cp]; fperm hm1,
          Or.inl fun _ hmr => by
            rw [bv64_signExtend_zero, BitVec.add_zero]; dsimp only [R_cp] at hmr
            exact ⟨_, by fperm hmr⟩, ?_⟩
        intro m2 hm2; dsimp only [R_cp] at hm2; apply hJ
        have hws_re : (region p 1200 ⋆ ((Eq (prk.At outPtr) ⋆ R) ⋆ region p_1 8)) m2 := by
          have h1 := b2r hprkL (by fperm hm2 : (Eq (prk.At p) ⋆ _) m2)
          have h2 := b2r (n := wlen) List.length_replicate
            (by fperm h1 : (Eq ((List.replicate wlen 0).At (p + bv64 hlen)) ⋆ _) m2)
          have h8 : (region p hlen ⋆ region (p + bv64 hlen) wlen ⋆
              region (p + bv64 (hlen + wlen)) (1200 - (hlen + wlen)) ⋆
              Eq (prk.At outPtr) ⋆ R ⋆ region p_1 8) m2 := by
            by_cases hp1 : p_1 = 0#64
            · simp only [hp1, ↓reduceIte, emp_sep] at h2; subst hp1
              have h := b2r (Int.toBytes_length 8 (0#64).toInt)
                (by fperm h2 : (bytes 0#64 z8b ⋆ _) m2); fperm h
            · simp only [hp1, ↓reduceIte, emp_sep] at h2
              have h := cell64_to_region_8 (by fperm h2 : (cell (t := i64) p_1 (bv64 hlen) ⋆ _) m2)
              fperm h
          rw [show (1200 : Nat) = (hlen + wlen) + (1200 - (hlen + wlen)) by omega,
            sep_region_split_eq (a := p) (by omega), sep_region_split_eq (a := p) (n1 := hlen)
            (n2 := wlen) (by omega)]; fperm h8
        exact zero_and_pop 1#64 m2 (Eq (prk.At outPtr) ⋆ R) hws_re hQ
    have finish_zero : Q (0#32, ()) m → wpRoInd (rs := [i32]) ro (M7E Ψ ro) (Ψ ro) Q_st X_st
        (tailExpr 0#64 c.hash.digestLen) m_st := fun hQ0 => by
      have hm_r : (region p 1200 ⋆ (Eq m ⋆ region p_1 8)) m_st := by
        have h := b2r (Int.toBytes_length 8 (0#64).toInt)
          (by fperm hm_ol' : (bytes p_1 z8b ⋆ _) m_st); fperm h
      dsimp only [tailExpr]; sym => fsteps; ftactic =>
      exact zero_and_pop 0#64 m_st (Eq m) hm_r (fun _ heq => heq ▸ hQ0)
    cases hhash : c.hash with
    | sha256 =>
      have hne384 : cid ≠ 0x1302#16 := fun h => by have x := hlen48.mp h; rw [hhash] at x; cases x
      have hne384_32 : cid.setWidth 32 ≠ 4866#32 :=
        fun h => hne384 (by have x := congrArg (BitVec.setWidth 16) h; simpa using x)
      simp only [hhash, Tls13Hash.digestLen, Spec.Ssl.SslTranscript.maxHashMsgBytes]
        at hspec finish_zero hTailOk
      sym => fsteps; ftactic =>
      by_cases hok : saltLen.toNat < HmacHkdf.maxMsgBytes ∧ secLen.toNat < HmacHkdf.maxMsgBytes
      · rw [ite_eq_left hok] at hspec
        rcases hspec with ⟨secBs, saltBs, R, hsecL, hsaltL, hmR, hrSec, hrSalt, hQ⟩
        obtain ⟨hm_pre, hPR_ro⟩ := hk_pre_m7 (n := 608) (by decide) hm_ol' hst_ro_all
        refine hcall hExt256 ?_; dsimp only [hk256WorkRoS, vals, Arg.val]; rw [ite_eq_left hok]
        refine ⟨secBs, saltBs, m, _, hsecL.symm, hsaltL.symm, by rw [add_sext0]; fperm hm_pre,
          fbr_eq_ext hm_pre hPR_ro hrSec, fbr_eq_ext hm_pre hPR_ro hrSalt, ?_⟩; intro m1 hm1
        rw [add_sext0] at hm1; apply hJ
        have hm1' := sep_mono (fun _ h => h ▸ hmR) (by fperm hm1 : (Eq m ⋆ _) m1)
        exact hTailOk 32 576 (Tls13Hash.sha256.hkdfExtract saltBs secBs) R m1
          (Tls13Hash.hkdfExtract_length .sha256 saltBs secBs) (by decide) rfl (by fperm hm1') hQ
      · rw [ite_eq_right hok] at hspec; refine hcall hExt256 ?_
        dsimp only [hk256WorkRoS, vals, Arg.val]; rw [ite_eq_right hok]; apply hJ
        exact finish_zero hspec
    | sha384 =>
      have heq384 : cid = 0x1302#16 := hlen48.mpr hhash; subst heq384
      simp only [hhash, Tls13Hash.digestLen, Spec.Ssl.SslTranscript.maxHashMsgBytes]
        at hspec finish_zero hTailOk
      sym => fsteps; ftactic =>
      by_cases hok : saltLen.toNat < M512 ∧ secLen.toNat < M512
      · rw [ite_eq_left (show saltLen.toNat < 2 ^ 56 ∧ secLen.toNat < 2 ^ 56 from hok)] at hspec
        rcases hspec with ⟨secBs, saltBs, R, hsecL, hsaltL, hmR, hrSec, hrSalt, hQ⟩
        obtain ⟨hm_pre, hPR_ro⟩ := hk_pre_m7 (n := 1200) (by decide) hm_ol' hst_ro_all
        refine hcall hExt384 ?_; dsimp only [hk384WorkRoS, vals, Arg.val]; rw [ite_eq_left hok]
        refine ⟨secBs, saltBs, m, _, hsecL, hsaltL, by rw [add_sext0]; fperm hm_pre,
          fbr_eq_ext hm_pre hPR_ro hrSec, fbr_eq_ext hm_pre hPR_ro hrSalt, ?_⟩; intro m1 hm1
        rw [add_sext0] at hm1; apply hJ
        have hm1' := sep_mono (fun _ h => h ▸ hmR) (by fperm hm1 : (Eq m ⋆ _) m1)
        exact hTailOk 48 1152 (Tls13Hash.sha384.hkdfExtract saltBs secBs) R m1
          (Tls13Hash.hkdfExtract_length .sha384 saltBs secBs) (by decide) rfl (by fperm hm1') hQ
      · rw [ite_eq_right (show ¬ (saltLen.toNat < 2 ^ 56 ∧ secLen.toNat < 2 ^ 56) from hok)]
          at hspec
        refine hcall hExt384 ?_; dsimp only [hk384WorkRoS, vals, Arg.val]
        rw [ite_eq_right hok]; apply hJ; exact finish_zero hspec

#assert_std3 bsslTls13M7Env_has_hmac256_ro
#assert_std3 bsslTls13M7Env_has_hmac384_ro
#assert_std3 bsslTls13M7Env_has_pm_hmac_hash
#assert_std3 bsslTls13M7Env_has_hs_hkdf_extract

end LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Hmac
