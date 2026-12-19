/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtNodeOps
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# Extended Validator Node Helpers Part 2 (`ExtNodeSymDt`)

FrameCalc WP proofs (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` bumps) for the remaining two node helper functions in
`Cpc/CheckCore/Src/ValidateExt.lean`:
- `cpc_check_node_dt_quant` (DT tester `0x00A3`, DT updater `0x00A4`, quantifiers `0x00A0`/`0x00A1`)
- `cpc_check_node_sym_mode` (`SYM_REF` with `S4-20` `varSym` sort check +
  `SYM_APP` with DT ctors/sels)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Arithmetic, Join, Field-Load, & Call Helpers -/

private theorem buf_len_le64 {base : BitVec 64} {bs : List UInt8}
    (h : base.toNat + bs.length < 2 ^ 64) : bs.length ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)

private theorem focus_certHdr_of_dag {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert) (hc : isCert = true)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    (bytes certPtr (certHdrAt cert).toBytes ⋆
      (bytes (certPtr + 64#64) (cert.drop 64) ⋆ (bytes in0Ptr in0 ⋆ R))) m := by
  subst hc; exact bytes_focus_certHdr hdag.2.2.1.1 (buf_len_le64 hdag.2.2.2.1) (cpcBufs_cert rfl hm)

private theorem dag_cert_sym_lim {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hc : isCert = true) :
    (probHdrAt in0).toWire.nSyms.toNat + (certHdrAt cert).toWire.nSymsX.toNat < 4294967295 := by
  subst hc; exact hdag.2.2.2.2.2.1

private theorem sep_assoc_r {P Q R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q ⋆ R) m) :
    (P ⋆ (Q ⋆ R)) m := pred_cast (sep_assoc _ _ _) h

private theorem sep_flip2 {P Q R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q ⋆ R) m) :
    (Q ⋆ (P ⋆ R)) m := pred_cast (sep_comm_l _ _ _) (pred_cast (sep_assoc _ _ _) h)

private theorem pool_rd_bound {wOff idx nPool bufLen : Nat}
    (hidx : idx < nPool) (hlen : 4 * (wOff + nPool) ≤ bufLen) :
    4 * (wOff + idx) + 4 ≤ bufLen := by
  rw [← Nat.mul_succ]
  exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hidx wOff)) hlen

private theorem pool_rd_bound_add {wOff a b nPool bufLen : Nat}
    (hab : a + b < nPool) (hlen : 4 * (wOff + nPool) ≤ bufLen) :
    4 * (wOff + a + b) + 4 ≤ bufLen := by
  rw [Nat.add_assoc]; exact pool_rd_bound hab hlen

private theorem pool_span_bound {wOff a b nPool bufLen : Nat}
    (hab : a + b ≤ nPool) (hlen : 4 * (wOff + nPool) ≤ bufLen) :
    4 * (wOff + a + b) ≤ bufLen := by
  rw [Nat.add_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hab wOff)) hlen

private theorem bv32_add1_toNat {j : BitVec 32} {n : Nat} (hj : j.toNat < n)
    (hn : n < 2 ^ 32) : (j + 1#32).toNat = j.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hj hn)]

private theorem bv32_sub1_toNat {x : BitVec 32} (h2 : 2 ≤ x.toNat) :
    (x - (1 : Val i32)).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (by decide : 1 ≤ 2) h2))

private theorem bv64_sw_add1_add_toNat (a b : BitVec 32) :
    (BitVec.setWidth 64 a + (1 : Val i64) + BitVec.setWidth 64 b).toNat =
      a.toNat + 1 + b.toNat := by
  have ha1 := cpc_bv64_sw_add_c_toNat a (c := 1) (by decide)
  change (BitVec.setWidth 64 a + BitVec.ofNat 64 1 + BitVec.setWidth 64 b).toNat = _
  rw [bv64_add_toNat (by
    rw [ha1, bv32_setWidth64_toNat]
    exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right a.isLt 1) b.isLt) (by decide)),
    ha1, bv32_setWidth64_toNat]

private theorem nat_lt_of_lt_succ_ne {k j : Nat} (hk : k < j + 1) (hne : k ≠ j) : k < j :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hne

private theorem add_lt_of_le_lt {a k m n : Nat} (hk : k < m) (hle : a + m ≤ n) : a + k < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a) hle

private theorem bv32_ofNat_u32_toNat (bs : List UInt8) (w : Nat) :
    (BitVec.ofNat 32 (u32AtBytes bs w)).toNat = u32AtBytes bs w := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt bs w)]

private theorem wp_join1_eq {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ (J : Cont [t]), wp Γ Q X ((bodies (J, ())).get Member.here (v, ())) m)
    (hentry : ∀ (J : Cont [t]), J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same (fun xs => xs = (v, ()))
    (fun J _ h => h ▸ hbody J) (fun J hJ => hentry J (hJ _ rfl))

private theorem wp_join2_eq {Γ : Env} {rs : List Ty} {t1 t2 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t1, t2]] → Blocks Val Cont rs [[t1, t2]]}
    {entry : Tup Cont [[t1, t2]] → Expr Val Cont rs} (v1 : Val t1) (v2 : Val t2)
    (hbody : ∀ (J : Cont [t1, t2]),
      wp Γ Q X ((bodies (J, ())).get Member.here (v1, v2, ())) m)
    (hentry : ∀ (J : Cont [t1, t2]), J (v1, v2, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same (fun xs => xs = (v1, v2, ()))
    (fun J _ h => h ▸ hbody J) (fun J hJ => hentry J (hJ _ rfl))

private theorem wp_join_ret64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {entry : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hentry : ∀ (J : Cont [i64]), (∀ r, Q (r, ()) m → J (r, ()) m) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (.var p.fst, ())) .nil) entry) m :=
  wp_join_same (ts := [i64]) (fun xs => Q xs m) (fun _ (_, ()) hq => hq)
    (fun J hJ => hentry J fun r hq => hJ (r, ()) hq)

private theorem ld_u32_16 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes addr bs ⋆ R) m)
    (hlen : bs.length = 16) (hs : (bs.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hb : off + 4 ≤ 16) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 (.var (addr + BitVec.ofNat 64 off)) k) m :=
  wp_load_bytes_off off rfl (by decide) hm rfl (by rw [hlen]; exact hb)
    (by rw [hlen]; decide) hs hk

private theorem ld_a0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (nr : CpcNodeRec) {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.a0) m) :
    wp Γ Q X (.load i32 (.var addr) k) m :=
  wp_load_bytes_zero rfl (by decide) hm rfl (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_a0 hk
private theorem ld_a1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (nr : CpcNodeRec) {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.a1) m) :
    wp Γ Q X (.load i32 (.var (addr + 4#64)) k) m :=
  ld_u32_16 4 hm nr.toBytes_length nr.slice_a1 (by decide) hk
private theorem ld_opar {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (nr : CpcNodeRec) {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.op_ar) m) :
    wp Γ Q X (.load i32 (.var (addr + 8#64)) k) m :=
  ld_u32_16 8 hm nr.toBytes_length nr.slice_op_ar (by decide) hk
private theorem ld_sid {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (nr : CpcNodeRec) {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.sort_id) m) :
    wp Γ Q X (.load i32 (.var (addr + 12#64)) k) m :=
  ld_u32_16 12 hm nr.toBytes_length nr.slice_sort_id (by decide) hk
private theorem ld_yka {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (yr : CpcSymRec) {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr yr.toBytes ⋆ R) m) (hk : wp Γ Q X (k yr.kind_arity) m) :
    wp Γ Q X (.load i32 (.var (addr + 4#64)) k) m :=
  ld_u32_16 4 hm yr.toBytes_length yr.slice_kind_arity (by decide) hk
private theorem ld_yret {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (yr : CpcSymRec) {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr yr.toBytes ⋆ R) m) (hk : wp Γ Q X (k yr.ret_sort) m) :
    wp Γ Q X (.load i32 (.var (addr + 8#64)) k) m :=
  ld_u32_16 8 hm yr.toBytes_length yr.slice_ret_sort (by decide) hk
private theorem ld_yoff {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (yr : CpcSymRec) {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr yr.toBytes ⋆ R) m) (hk : wp Γ Q X (k yr.arg_pool_off) m) :
    wp Γ Q X (.load i32 (.var (addr + 12#64)) k) m :=
  ld_u32_16 12 hm yr.toBytes_length yr.slice_arg_pool_off (by decide) hk
private theorem ld_pns {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ph.toBytes ⋆ R) m) (hk : wp Γ Q X (k ph.n_sorts) m) :
    wp Γ Q X (.load i32 (.var (base + 8#64)) k) m :=
  wp_load_hdr64_u32 8 hm rfl ph.toBytes_length (by decide) ph.slice_n_sorts hk
private theorem ld_pnsy {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ph.toBytes ⋆ R) m) (hk : wp Γ Q X (k ph.n_syms) m) :
    wp Γ Q X (.load i32 (.var (base + 12#64)) k) m :=
  wp_load_hdr64_u32 12 hm rfl ph.toBytes_length (by decide) ph.slice_n_syms hk
private theorem ld_pnp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ph.toBytes ⋆ R) m) (hk : wp Γ Q X (k ph.n_pool) m) :
    wp Γ Q X (.load i32 (.var (base + 20#64)) k) m :=
  wp_load_hdr64_u32 20 hm rfl ph.toBytes_length (by decide) ph.slice_n_pool hk
private theorem ld_cns {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ch.toBytes ⋆ R) m) (hk : wp Γ Q X (k ch.n_sorts_x) m) :
    wp Γ Q X (.load i32 (.var (base + 8#64)) k) m :=
  wp_load_hdr64_u32 8 hm rfl ch.toBytes_length (by decide) ch.slice_n_sorts_x hk
private theorem ld_cnsy {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ch.toBytes ⋆ R) m) (hk : wp Γ Q X (k ch.n_syms_x) m) :
    wp Γ Q X (.load i32 (.var (base + 12#64)) k) m :=
  wp_load_hdr64_u32 12 hm rfl ch.toBytes_length (by decide) ch.slice_n_syms_x hk
private theorem ld_cnp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ch.toBytes ⋆ R) m) (hk : wp Γ Q X (k ch.n_pool_x) m) :
    wp Γ Q X (.load i32 (.var (base + 20#64)) k) m :=
  wp_load_hdr64_u32 20 hm rfl ch.toBytes_length (by decide) ch.slice_n_pool_x hk

private theorem call_addr_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (isCert : Bool) {in0Ptr certPtr : BitVec 64} {nidW : BitVec 32} {nid : Nat}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {k : Val i64 × Unit → Expr Val Cont rs}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert) (hnid : nidW.toNat = nid)
    (hlt : nid < rawNodeBound isCert in0 cert) (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (rawNodeAddr in0Ptr certPtr in0 cert nid, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_addr"
      (.var in0Ptr, .var certPtr, .var nidW, ()) k) m := by
  apply wp_call_of_spec; apply hAddr
  exact ⟨isCert, in0, cert, R, hdag, hnid ▸ hlt, hm, hnid ▸ hk⟩

private theorem call_spack_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (isCert : Bool) {in0Ptr certPtr : BitVec 64} {nSorts sidW : BitVec 32} {sid : Nat}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {k : Val i64 × Unit → Expr Val Cont rs}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hns : nSorts.toNat = (probHdrAt in0).toWire.nSorts.toNat) (hsid : sidW.toNat = sid)
    (hlt : sid < rawSortBound isCert in0 cert) (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (rawSortPack in0 cert nSorts.toNat sid, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_sort_pack"
      (.var in0Ptr, .var certPtr, .var nSorts, .var sidW, ()) k) m := by
  apply wp_call_of_spec; apply hSortPk
  exact ⟨isCert, in0, cert, R, hdag, hns, hsid ▸ hlt, hm, hsid ▸ hk⟩

private theorem call_nodesp_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (isCert : Bool) {in0Ptr certPtr : BitVec 64} {nidW : BitVec 32} {nid : Nat}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {k : Val i64 × Unit → Expr Val Cont rs}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert) (hnid : nidW.toNat = nid)
    (hlt : nid < rawNodeBound isCert in0 cert)
    (hs : (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (rawNodeSpack in0 cert nid, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack"
      (.var in0Ptr, .var certPtr, .var nidW, ()) k) m := by
  apply wp_call_of_spec; apply hNodeSp
  exact ⟨isCert, in0, cert, R, hdag, hnid ▸ hlt, hnid ▸ hs, hm, hnid ▸ hk⟩

private theorem call_pool_base {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (isCert : Bool) {in0Ptr certPtr : BitVec 64} {a2 : Arg Val i32}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {k : Val i64 × Unit → Expr Val Cont rs}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hflag : a2.val ≠ 0#32 → isCert = true) (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (rawLocalPoolBase (a2.val != 0#32) in0Ptr certPtr in0 cert, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_local_pool_base"
      (.var in0Ptr, .var certPtr, a2, ()) k) m := by
  apply wp_call_of_spec; apply hPoolBase
  exact ⟨isCert, in0, cert, R, hdag, hflag, hm, hk⟩

private theorem call_rd32_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {subBase base wordIdx : BitVec 64} {bs : List UInt8} {baseWord wIdx : Nat}
    {R : Mem 64 → Prop} {k : Val i32 × Unit → Expr Val Cont rs}
    (hsub : subBase = base + BitVec.ofNat 64 (4 * baseWord))
    (hlen : base.toNat + bs.length < 2 ^ 64) (hw : baseWord + wordIdx.toNat = wIdx)
    (hbnd : 4 * wIdx + 4 ≤ bs.length) (hm : (bytes base bs ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes bs wIdx), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
      (.var subBase, .var wordIdx, ()) k) m := by
  apply wp_call_of_spec; apply hRd32
  exact ⟨base, bs, baseWord, R, hsub, hlen, hw ▸ hbnd, hm, hw ▸ hk⟩

private theorem call_pool_lt_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hPoolLt : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec)
    {poolBase base : BitVec 64} {off count bound : BitVec 32}
    {bs : List UInt8} {poolWordOff wOff cntN nPool : Nat} {R : Mem 64 → Prop}
    {k : Val i64 × Unit → Expr Val Cont rs}
    (hsub : poolBase = base + BitVec.ofNat 64 (4 * poolWordOff))
    (hlen : base.toNat + bs.length < 2 ^ 64)
    (hw : poolWordOff + off.toNat = wOff) (hc : count.toNat = cntN)
    (hspan : off.toNat + cntN ≤ nPool) (hplen : 4 * (poolWordOff + nPool) ≤ bs.length)
    (hm : (bytes base bs ⋆ R) m)
    (hk : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawPoolLt bs wOff cntN bound.toNat) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32, i32]) (bs := [i64]) "cpc_check_pool_lt"
      (.var poolBase, .var off, .var count, .var bound, ()) k) m := by
  apply wp_call_of_spec; apply hPoolLt
  refine ⟨base, bs, poolWordOff, R, hsub, hlen, Nat.le_of_lt_succ count.isLt,
    hc.symm ▸ pool_span_bound hspan hplen, hm, fun r h01 h1 => hk r h01 (fun hr =>
      hw ▸ hc ▸ h1 hr)⟩

private theorem cert_sym_bounds_eq {isCertW : BitVec 32} {in0 cert : List UInt8}
    (hc : (isCertW != 0#32) = true)
    (hlim : (probHdrAt in0).toWire.nSyms.toNat + (certHdrAt cert).toWire.nSymsX.toNat <
      4294967295) :
    ((probHdrAt in0).n_syms + (certHdrAt cert).n_syms_x).toNat = rawSymBound (isCertW != 0#32) in0
      cert ∧
    (certHdrAt cert).n_pool_x.toNat = (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1 := by
  refine ⟨?_, by simp only [rawLocalPoolLit, hc, ↓reduceIte]; rfl⟩
  simp only [rawSymBound, hc, ↓reduceIte]; rw [BitVec.toNat_add]
  change ((probHdrAt in0).toWire.nSyms.toNat + (certHdrAt cert).toWire.nSymsX.toNat) % 2 ^ 32 = _
  exact Nat.mod_eq_of_lt (Nat.lt_trans hlim (by decide))

private theorem prob_sym_bounds_eq {isCertW : BitVec 32} {in0 cert : List UInt8}
    (heq0 : isCertW = 0#32) :
    (probHdrAt in0).n_syms.toNat = rawSymBound (isCertW != 0#32) in0 cert ∧
    (probHdrAt in0).n_pool.toNat = (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1 := by
  have hf : (isCertW != 0#32) = false := heq0 ▸ bne_self_eq_false 0#32
  exact ⟨by simp only [rawSymBound, hf, Bool.false_eq_true, ↓reduceIte]; rfl,
    by simp only [rawLocalPoolLit, hf, Bool.false_eq_true, ↓reduceIte]; rfl⟩

private theorem sym_app_ptrs_eq' {isCert symIsC : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {a0 argOff : BitVec 32} {sOff : Nat}
    (hpb1 : rawLocalPoolBase isCert in0Ptr certPtr in0 cert =
      (if isCert then certPtr else in0Ptr) +
        BitVec.ofNat 64 (4 * ((rawLocalPoolLit isCert in0 cert).2.1 / 4)))
    (hpb2 : rawLocalPoolBase symIsC in0Ptr certPtr in0 cert =
      (if symIsC then certPtr else in0Ptr) + BitVec.ofNat 64 (4 * (sOff / 4))) :
    (rawLocalPoolBase isCert in0Ptr certPtr in0 cert + ((BitVec.setWidth 64 a0 + 1#64) <<< 2) =
      (if isCert then certPtr else in0Ptr) +
        BitVec.ofNat 64 (4 * ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + a0.toNat + 1))) ∧
    (rawLocalPoolBase symIsC in0Ptr certPtr in0 cert + (BitVec.setWidth 64 argOff <<< 2) =
      (if symIsC then certPtr else in0Ptr) +
        BitVec.ofNat 64 (4 * (sOff / 4 + argOff.toNat))) := by
  refine ⟨?_, ?_⟩
  · have h1 : (BitVec.setWidth 64 a0 + 1#64).toNat = a0.toNat + 1 :=
      cpc_bv64_sw_add_c_toNat a0 (c := 1) (by decide)
    have hlt : 4 * (BitVec.setWidth 64 a0 + 1#64).toNat < 2 ^ 64 :=
      h1 ▸ Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right a0.isLt 1)
        (by decide)) (by decide)
    rw [hpb1, show (BitVec.setWidth 64 a0 + 1#64) <<< (2 : Nat) =
      (BitVec.setWidth 64 a0 + 1#64) <<< 2#64 from rfl, bv64_shl2_eq hlt, h1,
      BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, Nat.add_assoc]
  · rw [hpb2, show BitVec.setWidth 64 argOff <<< (2 : Nat) =
      BitVec.setWidth 64 argOff <<< 2#64 from rfl, bv32_sw64_shl2_eq, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← Nat.mul_add]

private theorem sym_pool_buf_focus {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {symId : Nat}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m)
    (hsymC : decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId) = true → isCert = true)
    (hslice : (rawSymPoolSlice in0 cert symId).1 =
      if decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId) then cert else in0) :
    let symIsC := decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId)
    ∃ RsB : Mem 64 → Prop,
      (bytes (if symIsC then certPtr else in0Ptr) (rawSymPoolSlice in0 cert symId).1 ⋆ RsB) m ∧
      (if symIsC then certPtr else in0Ptr).toNat +
        (rawSymPoolSlice in0 cert symId).1.length < 2 ^ 64 := by
  dsimp only; rw [hslice]
  cases hsc : decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, cpcBufs_in0 hm, hdag.2.1⟩
  · have hc := hsymC hsc
    have hcertB := hdag.2.2; simp only [hc, ↓reduceIte] at hcertB
    simp only [↓reduceIte]
    exact ⟨_, cpcBufs_cert hc hm, hcertB.2.1⟩

local fc_recipe! symdt_sym_bounds (hmPh hdag hm symB locNP hsymB hlocNP) := "
  fsteps_straight; refine ld_pnsy $hmPh (ld_pnp $hmPh ?_)
  fsteps_straight
  refine wp_join_same (ts := [i32, i32])
    (fun (sb, np, ()) => sb.toNat = rawSymBound isCert in0 cert ∧
      np.toNat = (rawLocalPoolLit isCert in0 cert).2.2.1)
    (fun _ ($symB, $locNP, ()) ⟨$hsymB, $hlocNP⟩ => ?_) (fun _ hJB => ?_)
  rotate_left
  { fguard_split hne0 heq0
    · have hc : (isCertW != 0#32) = true := bne_iff_ne.mpr hne0
      have hmCh := focus_certHdr_of_dag $hdag hc $hm
      fsteps_straight; refine ld_pnsy $hmPh (ld_cnsy hmCh (ld_cnp hmCh ?_))
      fsteps_straight
      exact hJB _ (cert_sym_bounds_eq (in0 := in0) (cert := cert) hc (dag_cert_sym_lim $hdag hc))
    · fsteps_straight; exact hJB _ (prob_sym_bounds_eq heq0) }"

local fc_recipe! symdt_sym_addr_a0 (nr hmNode hmPh hdag hm hsymP hJS) := "
  fsteps_straight; refine ld_a0 $nr $hmNode (ld_pnsy $hmPh ?_)
  fguard_split hltP hgeP
  · fsteps_straight; refine ld_pns $hmPh (ld_a0 $nr $hmNode ?_); fsteps_straight
    exact prob_sym_addr_eq in0Ptr certPtr hltP ▸ $hJS
  · have hc : (isCertW != 0#32) = true := $hsymP.1 (decide_eq_true hgeP)
    have hmCh := focus_certHdr_of_dag $hdag hc $hm
    fsteps_straight; refine ld_cns hmCh (ld_a0 $nr $hmNode ?_)
    fsteps_straight; refine ld_pnsy $hmPh ?_; fsteps_straight
    exact cert_sym_addr_eq in0Ptr certPtr hgeP ▸ $hJS"

local fc_recipe! symdt_sym_addr_pb (sid hsMod symIsC hmPh hdag hm hsymP hPoolBase hJS) := "
  fsteps_straight; refine ld_pnsy $hmPh ?_
  fguard_split hltB hgeB
  · have hltP : $sid < (probHdrAt in0).toWire.nSyms.toNat := $hsMod ▸ hltB
    have hsymF : $symIsC = false := decide_eq_false (Nat.not_le.mpr hltP)
    fsteps_straight; refine ld_pns $hmPh ?_; fsteps_straight
    refine call_pool_base $hPoolBase isCert $hdag (fun h => absurd rfl h) $hm ?_
    fsteps_straight
    have hsa := prob_sym_addr_eq in0Ptr certPtr (cert := cert) (sidW := BitVec.ofNat 32 $sid)
      ($hsMod.symm ▸ hltP)
    rw [$hsMod] at hsa
    exact hsa ▸ (show rawLocalPoolBase (0#32 != 0#32) in0Ptr certPtr in0 cert =
      rawLocalPoolBase $symIsC in0Ptr certPtr in0 cert by rw [hsymF]; rfl) ▸ $hJS
  · have hgeP : (probHdrAt in0).toWire.nSyms.toNat ≤ $sid := $hsMod ▸ hgeB
    have hsymT : $symIsC = true := decide_eq_true hgeP
    have hc : (isCertW != 0#32) = true := $hsymP.1 hsymT
    have hmCh := focus_certHdr_of_dag $hdag hc $hm
    fsteps_straight; refine ld_cns hmCh (ld_pnsy $hmPh ?_); fsteps_straight
    refine call_pool_base $hPoolBase isCert $hdag (fun _ => hc) $hm ?_
    fsteps_straight
    have hsa := cert_sym_addr_eq in0Ptr certPtr (cert := cert) (sidW := BitVec.ofNat 32 $sid)
      ($hsMod.symm ▸ hgeP)
    rw [$hsMod] at hsa
    exact hsa ▸ (show rawLocalPoolBase (1#32 != 0#32) in0Ptr certPtr in0 cert =
      rawLocalPoolBase $symIsC in0Ptr certPtr in0 cert by rw [hsymT]; rfl) ▸ $hJS"

/-! ## 2. `cpc_check_node_dt_quant` WP Proof -/

public theorem cpc_check_node_dt_quant_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolLt : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec)
    (hIsVar : Γ.Has "cpc_is_var_sym_node" cpcIsVarSymNodeSpec) :
    ∀ xs m Q X, cpcCheckNodeDtQuantSpec xs m Q X →
      Func.wp Γ cpc_check_node_dt_quant_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, ⟨⟩⟩ m Q X
    ⟨mode, in0, cert, R, hdagm, hSymsP, hSymsC, hselfLt, hsortLt, hprev, hm, hQ⟩
  let isCert : Bool := isCertW != 0#32
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdag := hdagm.1; let nr := rawNodeRec in0 cert selfId.toNat
  have hlpB := rawLocalPoolLit_bounds_proj hdag; dsimp only at hlpB
  dsimp only [Func.wp, cpc_check_node_dt_quant_body]
  fsteps_straight; refine call_addr_at hAddr isCert hdag rfl hselfLt hm ?_
  obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hm
  have hmPh := sep_assoc_r hmBoth; have hmNode := sep_flip2 hmBoth
  fsteps_straight; refine ld_opar nr hmNode (ld_opar nr hmNode ?_); fsteps_straight
  refine ld_pns hmPh (ld_sid nr hmNode ?_)
  fsteps_straight; refine call_spack_at hSortPk isCert hdag rfl rfl hsortLt hm ?_
  frecipe symdt_sym_bounds hmPh hdag hm symB locNP hsymB hlocNP
  fguard_split hopEq _
  · fguard_ok herr0 => harEq
    fguard_ok herr0 => hdsp
    fsteps_straight; refine ld_a0 nr hmNode ?_; fguard_ok herr0 => ha0B
    have ha0Lt : nr.a0.toNat < rawSymBound isCert in0 cert := hsymB ▸ ha0B
    fsteps_straight; refine ld_a1 nr hmNode ?_; fguard_ok herr0 => ha1Lt
    have hsymP := rawDagSymMode_props hdag hSymsP hSymsC ha0Lt; dsimp only at hsymP
    obtain ⟨Rsym, hmSymAll⟩ := rawDag_focus_sym hdag ha0Lt hm
    have hmSym := sep_flip2 hmSymAll
    refine wp_join1_eq (rawSymAddr in0Ptr certPtr in0 cert nr.a0.toNat) (fun _ => by
        let yr := rawSymRec in0 cert nr.a0.toNat
        fsteps_straight; refine ld_yka yr hmSym ?_; fguard_ok herr0 => hctor
        fsteps_straight; refine ld_pns hmPh (ld_yret yr hmSym ?_)
        fsteps_straight; refine call_spack_at hSortPk isCert hdag rfl rfl hsymP.2.2.2.2.1 hm ?_
        fguard_ok herr0 => hdtTag
        refine wp_join_ret64 (fun _ hJT => by
          fsteps_straight; refine ld_a1 nr hmNode ?_; fsteps_straight
          refine call_nodesp_at hNodeSp isCert hdag rfl (Nat.lt_trans ha1Lt hselfLt)
            (hprev _ ha1Lt).1 hm ?_
          fguard_split hspEq _
          · fsteps_straight
            exact hJT 1#64 (hQ 1#64 (Or.inr rfl) fun _ =>
              Or.inl ⟨hopEq, harEq, hdsp, ha0Lt, ha1Lt, hctor, hdtTag, hspEq⟩)
          · fsteps_straight; exact hJT 0#64 herr0))
      (fun _ hJS => by frecipe symdt_sym_addr_a0 nr hmNode hmPh hdag hm hsymP hJS)
  · fsteps_straight
    refine call_pool_base hPoolBase isCert hdag (fun h => bne_iff_ne.mpr h) hm ?_
    fguard_split hopEq _
    · fguard_ok herr0 => harEq
      fsteps_straight; refine ld_a1 nr hmNode ?_; fguard_ok herr0 => ha1Eq
      fsteps_straight; refine ld_a0 nr hmNode ?_
      have ha0p3 := cpc_bv64_sw_add_c_toNat nr.a0 (c := 3) (by decide)
      fguard_ok herr0 => hpbB
      have ha03Le : nr.a0.toNat + 3 ≤ (rawLocalPoolLit isCert in0 cert).2.2.1 :=
        hlocNP ▸ ha0p3 ▸ bv32_setWidth64_toNat locNP ▸ hpbB
      have ha0p1 : (BitVec.setWidth 64 nr.a0 + (1 : Val i64)).toNat = nr.a0.toNat + 1 :=
        cpc_bv64_sw_add_c_toNat nr.a0 (by decide)
      have ha0p2 : (BitVec.setWidth 64 nr.a0 + (2 : Val i64)).toNat = nr.a0.toNat + 2 :=
        cpc_bv64_sw_add_c_toNat nr.a0 (by decide)
      obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hm
      let wOff := (rawLocalPoolLit isCert in0 cert).2.1 / 4
      fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
      refine call_rd32_at hRd32 hlpB.2.2.1 hlpB.1 (wIdx := wOff + nr.a0.toNat)
        (by dsimp only; rw [bv32_setWidth64_toNat])
        (pool_rd_bound (add_lt_of_le_lt (k := 0) (by decide) ha03Le) hlpB.2.2.2.1) hmBuf ?_
      fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
      refine call_rd32_at hRd32 hlpB.2.2.1 hlpB.1 (wIdx := wOff + nr.a0.toNat + 1)
        (by dsimp only; rw [ha0p1, Nat.add_assoc])
        (pool_rd_bound_add (add_lt_of_le_lt (by decide) ha03Le) hlpB.2.2.2.1) hmBuf ?_
      fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
      refine call_rd32_at hRd32 hlpB.2.2.1 hlpB.1 (wIdx := wOff + nr.a0.toNat + 2)
        (by dsimp only; rw [ha0p2, Nat.add_assoc])
        (pool_rd_bound_add (add_lt_of_le_lt (by decide) ha03Le) hlpB.2.2.2.1) hmBuf ?_
      let selSym := u32AtBytes (rawLocalPoolLit isCert in0 cert).1 (wOff + nr.a0.toNat)
      let scrut := u32AtBytes (rawLocalPoolLit isCert in0 cert).1 (wOff + nr.a0.toNat + 1)
      let newVal := u32AtBytes (rawLocalPoolLit isCert in0 cert).1 (wOff + nr.a0.toNat + 2)
      have hselMod : (BitVec.ofNat 32 selSym).toNat = selSym := bv32_ofNat_u32_toNat _ _
      have hscrMod : (BitVec.ofNat 32 scrut).toNat = scrut := bv32_ofNat_u32_toNat _ _
      have hnvMod : (BitVec.ofNat 32 newVal).toNat = newVal := bv32_ofNat_u32_toNat _ _
      fguard_ok herr0 => hsB
      have hselLt : selSym < rawSymBound isCert in0 cert := hselMod ▸ hsymB ▸ hsB
      fguard_ok herr0 => hscB
      have hscrLt : scrut < selfId.toNat := hscrMod ▸ hscB
      fguard_ok herr0 => hnvB
      have hnvLt : newVal < selfId.toNat := hnvMod ▸ hnvB
      have hsymP := rawDagSymMode_props hdag hSymsP hSymsC hselLt; dsimp only at hsymP
      let symIsC := decide ((probHdrAt in0).toWire.nSyms.toNat ≤ selSym)
      obtain ⟨Rsym, hmSymAll⟩ := rawDag_focus_sym hdag hselLt hm
      have hmSym := sep_flip2 hmSymAll
      fsteps_straight
      refine wp_join2_eq (rawSymAddr in0Ptr certPtr in0 cert selSym)
        (rawLocalPoolBase symIsC in0Ptr certPtr in0 cert) (fun _ => by
          let yr := rawSymRec in0 cert selSym
          fsteps_straight; refine ld_yka yr hmSym ?_; fguard_ok herr0 => hselK
          fsteps_straight; refine ld_yka yr hmSym ?_; fguard_ok herr0 => har1
          have har1Nat : (yr.kind_arity >>> 8).toNat = 1 := congrArg BitVec.toNat har1
          fsteps_straight
          refine call_nodesp_at hNodeSp isCert hdag hscrMod (Nat.lt_trans hscrLt hselfLt)
            (hprev _ hscrLt).1 hm ?_
          fguard_ok herr0 => hdtTag; fguard_ok herr0 => hdspEq
          fsteps_straight; refine ld_yoff yr hmSym ?_
          obtain ⟨RsBuf, hmSBuf, hsFit⟩ := sym_pool_buf_focus hdag hm hsymP.1 hsymP.2.1
          fsteps_straight
          refine call_rd32_at hRd32 hsymP.2.2.1 hsFit
            (wIdx := (rawSymPoolSlice in0 cert selSym).2 / 4 + yr.arg_pool_off.toNat)
            (by dsimp only; rw [bv32_setWidth64_toNat])
            (by
              rw [← Nat.mul_succ]; have h := hsymP.2.2.2.2.2.1
              rwa [show ((rawSymRec in0 cert selSym).kind_arity >>> 8).toNat = 1 from har1Nat] at h)
            hmSBuf ?_
          let selArgSid := u32AtBytes (rawSymPoolSlice in0 cert selSym).1
            ((rawSymPoolSlice in0 cert selSym).2 / 4 + yr.arg_pool_off.toNat)
          have hsasMod : (BitVec.ofNat 32 selArgSid).toNat = selArgSid := bv32_ofNat_u32_toNat _ _
          have hsasLt : selArgSid < rawSortBound isCert in0 cert := by
            have h0 := hsymP.2.2.2.2.2.2 0 (har1Nat.symm ▸ by decide); rwa [Nat.add_zero] at h0
          fsteps_straight; refine ld_pns hmPh ?_; fsteps_straight
          refine call_spack_at hSortPk isCert hdag rfl hsasMod hsasLt hm ?_
          fguard_ok herr0 => hsasSp
          fsteps_straight; refine ld_pns hmPh (ld_yret yr hmSym ?_); fsteps_straight
          refine call_spack_at hSortPk isCert hdag rfl rfl hsymP.2.2.2.2.1 hm ?_
          fsteps_straight
          refine call_nodesp_at hNodeSp isCert hdag hnvMod (Nat.lt_trans hnvLt hselfLt)
            (hprev _ hnvLt).1 hm ?_
          fguard_ok herr0 => hretSp
          fsteps_straight; refine wp_join0_same
            ((rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat yr.ret_sort.toNat >>> 32) =
                4#64 → yr.ret_sort.toNat = (rawNodeRec in0 cert newVal).sort_id.toNat)
            (fun _ harrEq => by
              fsteps_straight
              exact hQ 1#64 (Or.inr rfl) fun _ =>
                Or.inr (Or.inl ⟨hopEq, harEq, ha1Eq, ha03Le, hselLt, hscrLt, hnvLt,
                  hselK, har1, hdtTag, hdspEq, hsasSp, ⟨hretSp, harrEq⟩⟩))
            (fun _ hJArr => by
              fguard_split _ hne4
              · fsteps_straight
                refine call_addr_at hAddr isCert hdag hnvMod (Nat.lt_trans hnvLt hselfLt) hm ?_
                obtain ⟨Rnv, hmNv⟩ := focus_rawNodeRec hdag (Nat.lt_trans hnvLt hselfLt) hm
                let nvr := rawNodeRec in0 cert newVal
                fsteps_straight; refine ld_yret yr hmSym (ld_sid nvr hmNv ?_)
                fguard_ok herr0 => hsidEq
                fsteps_straight; exact hJArr (fun _ => congrArg BitVec.toNat hsidEq)
              · fsteps_straight; exact hJArr (fun h4 => absurd h4 hne4)))
        (fun _ hJS => by
          frecipe symdt_sym_addr_pb selSym hselMod symIsC hmPh hdag hm hsymP hPoolBase hJS)
    · fsteps_straight; refine wp_join0_same ((nr.op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨
        (nr.op_ar &&& 0xFFFF#32) = 0x00A1#32)
        (fun _ hop => by
          fguard_ok herr0 => harEq
          fsteps_straight; refine ld_a1 nr hmNode ?_; fguard_ok herr0 => ha1Ge2
          fsteps_straight; refine ld_a0 nr hmNode (ld_a1 nr hmNode ?_)
          have ha01Add := cpc_bv64_sw_add_toNat nr.a0 nr.a1
          fguard_ok herr0 => hpbB
          have ha01Le : nr.a0.toNat + nr.a1.toNat ≤ (rawLocalPoolLit isCert in0 cert).2.2.1 :=
            hlocNP ▸ ha01Add ▸ bv32_setWidth64_toNat locNP ▸ hpbB
          fguard_ok herr0 => hdsp
          obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hm
          let wOff := (rawLocalPoolLit isCert in0 cert).2.1 / 4
          fsteps_straight; refine ld_a0 nr hmNode (ld_a1 nr hmNode ?_); fsteps_straight
          refine call_pool_lt_at hPoolLt hlpB.2.2.1 hlpB.1 rfl rfl ha01Le hlpB.2.2.2.1 hmBuf
            (fun rp hrp01 hrp1 => ?_)
          fguard_ok herr0 => hrpNe
          have hplt : RawPoolLt (rawLocalPoolLit isCert in0 cert).1
              (wOff + nr.a0.toNat) nr.a1.toNat selfId.toNat := hrp1 (hrp01.resolve_left hrpNe)
          fsteps_straight; refine ld_a1 nr hmNode ?_
          have hnvNat : (nr.a1 - (1 : Val i32)).toNat = nr.a1.toNat - 1 := bv32_sub1_toNat ha1Ge2
          have hnvLtA1 : nr.a1.toNat - 1 < nr.a1.toNat :=
            Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) ha1Ge2) Nat.zero_lt_one
          fsteps_straight; refine wp_loop_inv_same (ts := [i32])
            (fun (j, ()) => j.toNat ≤ (nr.a1 - (1 : Val i32)).toNat ∧
              ∀ k < j.toNat, RawIsVarSymNode in0 cert
                (u32AtBytes (rawLocalPoolLit isCert in0 cert).1 (wOff + nr.a0.toNat + k)))
            (fun (j, ()) => (nr.a1 - (1 : Val i32)).toNat - j.toNat)
            (fun _ hJ0 => by
              fsteps_straight
              exact hJ0 (0#32, ()) ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
            (fun _ (j, ()) ⟨hjLe, hvars⟩ ih => ?_)
          fguard_split hjLt hjGe
          · have hjLt : j.toNat < (nr.a1 - (1 : Val i32)).toNat := hjLt
            have hjLtA1 : j.toNat < nr.a1.toNat := Nat.lt_trans (hnvNat ▸ hjLt) hnvLtA1
            have ha0jAdd := cpc_bv64_sw_add_toNat nr.a0 j
            fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
            refine call_rd32_at hRd32 hlpB.2.2.1 hlpB.1 (wIdx := wOff + nr.a0.toNat + j.toNat)
              (by dsimp only; rw [ha0jAdd, Nat.add_assoc])
              (pool_rd_bound_add (add_lt_of_le_lt hjLtA1 ha01Le) hlpB.2.2.2.1) hmBuf ?_
            let vid := u32AtBytes (rawLocalPoolLit isCert in0 cert).1 (wOff + nr.a0.toNat + j.toNat)
            have hvidMod : (BitVec.ofNat 32 vid).toNat = vid := bv32_ofNat_u32_toNat _ _
            have hvidLtSelf : vid < selfId.toNat := hplt j.toNat hjLtA1
            fsteps_straight; apply wp_call_of_spec; apply hIsVar
            refine ⟨mode, isCert, in0, cert, R, hdagm,
              hvidMod.symm ▸ Nat.lt_trans hvidLtSelf hselfLt,
              hvidMod.symm ▸ (hprev _ hvidLtSelf).2, hm, fun rv hrv01 hrv1 => ?_⟩
            fguard_ok herr0 => hrvNe
            have hvarJ : RawIsVarSymNode in0 cert vid := hvidMod ▸ hrv1 (hrv01.resolve_left hrvNe)
            have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
              bv32_add1_toNat hjLt (nr.a1 - (1 : Val i32)).isLt
            fsteps_straight
            refine ih (j + 1#32, ())
              (by dsimp only; rw [hj1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _))
              ⟨hj1 ▸ hjLt, fun k hk => ?_⟩
            by_cases hkj : k = j.toNat
            · exact hkj ▸ hvarJ
            · exact hvars k (nat_lt_of_lt_succ_ne (hj1 ▸ hk) hkj)
          · have hjEq : j.toNat = nr.a1.toNat - 1 := hnvNat ▸ Nat.le_antisymm hjLe hjGe
            have ha0nvAdd : (BitVec.setWidth 64 nr.a0 +
                BitVec.setWidth 64 (nr.a1 - (1 : Val i32))).toNat =
                nr.a0.toNat + (nr.a1.toNat - 1) := by rw [cpc_bv64_sw_add_toNat, hnvNat]
            fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
            refine call_rd32_at hRd32 hlpB.2.2.1 hlpB.1
              (wIdx := wOff + nr.a0.toNat + (nr.a1.toNat - 1))
              (by dsimp only; rw [ha0nvAdd, Nat.add_assoc])
              (pool_rd_bound_add (add_lt_of_le_lt hnvLtA1 ha01Le) hlpB.2.2.2.1) hmBuf ?_
            let body := u32AtBytes (rawLocalPoolLit isCert in0 cert).1
              (wOff + nr.a0.toNat + (nr.a1.toNat - 1))
            have hbodyMod : (BitVec.ofNat 32 body).toNat = body := bv32_ofNat_u32_toNat _ _
            have hbodyLtSelf : body < selfId.toNat := hplt (nr.a1.toNat - 1) hnvLtA1
            refine wp_join_ret64 (fun _ hJT => by
              fsteps_straight
              refine call_nodesp_at hNodeSp isCert hdag hbodyMod (Nat.lt_trans hbodyLtSelf hselfLt)
                (hprev _ hbodyLtSelf).1 hm ?_
              fguard_split hbodyBool _
              · fsteps_straight
                exact hJT 1#64 (hQ 1#64 (Or.inr rfl) fun _ =>
                  Or.inr (Or.inr ⟨hop, harEq, ha1Ge2, ha01Le, hdsp, hplt,
                    fun k hk => hvars k (hjEq.symm ▸ hk), hbodyBool⟩))
              · fsteps_straight; exact hJT 0#64 herr0))
        (fun _ hJQ => by
          fguard_split hA0 => exact hJQ (Or.inl hA0)
          fguard_split hA1 => exact hJQ (Or.inr hA1)
          fsteps_straight; exact herr0)

/-! ## 3. `cpc_check_node_sym_mode` WP Proof -/

public theorem cpc_check_node_sym_mode_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolLt : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec)
    (hAppArgs : Γ.Has "cpc_check_sym_app_args" cpcCheckSymAppArgsSpec) :
    ∀ xs m Q X, cpcCheckNodeSymModeSpec xs m Q X →
      Func.wp Γ cpc_check_node_sym_mode_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, mode, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hdagm, hSymsP, hSymsC, hselfLt, hsortLt, hprev, hm, hQ⟩
  let isCert : Bool := isCertW != 0#32
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdag := hdagm.1; let nr := rawNodeRec in0 cert selfId.toNat
  have hlpB := rawLocalPoolLit_bounds_proj hdag; dsimp only at hlpB
  dsimp only [Func.wp, cpc_check_node_sym_mode_body]
  fsteps_straight; refine call_addr_at hAddr isCert hdag rfl hselfLt hm ?_
  obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hm
  have hmPh := sep_assoc_r hmBoth; have hmNode := sep_flip2 hmBoth
  fsteps_straight; refine ld_opar nr hmNode (ld_opar nr hmNode ?_); fsteps_straight
  refine ld_pns hmPh (ld_sid nr hmNode ?_)
  fsteps_straight; refine call_spack_at hSortPk isCert hdag rfl rfl hsortLt hm ?_
  frecipe symdt_sym_bounds hmPh hdag hm symB locNP hsymB hlocNP
  fguard_split har5 harNe5
  · fguard_ok herr0 => hop0
    fsteps_straight; refine ld_a1 nr hmNode ?_; fguard_ok herr0 => ha1_0
    fsteps_straight; refine ld_a0 nr hmNode ?_; fguard_ok herr0 => ha0B
    have ha0Lt : nr.a0.toNat < rawSymBound isCert in0 cert := hsymB ▸ ha0B
    have hsymP := rawDagSymMode_props hdag hSymsP hSymsC ha0Lt; dsimp only at hsymP
    obtain ⟨Rsym, hmSymAll⟩ := rawDag_focus_sym hdag ha0Lt hm
    have hmSym := sep_flip2 hmSymAll
    refine wp_join1_eq (rawSymAddr in0Ptr certPtr in0 cert nr.a0.toNat) (fun _ => by
        let yr := rawSymRec in0 cert nr.a0.toNat
        fsteps_straight; refine ld_yka yr hmSym (ld_yka yr hmSym ?_); fguard_ok herr0 => har0
        fsteps_straight
        refine wp_join0_same ((yr.kind_arity &&& 0xFF#32) = 1#32 → yr.ret_sort = nr.sort_id)
          (fun _ hvarSort => by
            fsteps_straight; refine ld_pns hmPh (ld_yret yr hmSym ?_); fsteps_straight
            refine call_spack_at hSortPk isCert hdag rfl rfl hsymP.2.2.2.2.1 hm ?_
            fguard_ok herr0 => hspEq
            fguard_split _ hne4B
            · fsteps_straight; refine ld_yret yr hmSym (ld_sid nr hmNode ?_)
              fguard_ok herr0 => hsidEq; fsteps_straight
              exact hQ 1#64 (Or.inr rfl) fun _ =>
                Or.inl ⟨har5, hop0, ha1_0, ha0Lt, har0, hvarSort,
                  rawSortMatchMode_of_exact ⟨hspEq, fun _ => congrArg BitVec.toNat hsidEq⟩⟩
            · fsteps_straight
              exact hQ 1#64 (Or.inr rfl) fun _ =>
                Or.inl ⟨har5, hop0, ha1_0, ha0Lt, har0, hvarSort,
                  rawSortMatchMode_of_exact ⟨hspEq, fun h4 => absurd (hspEq ▸ h4) hne4B⟩⟩)
          (fun _ hJV => by
            fguard_split _ hne
            · fsteps_straight; refine ld_yret yr hmSym (ld_sid nr hmNode ?_)
              fguard_ok herr0 => heq; fsteps_straight; exact hJV (fun _ => heq)
            · fsteps_straight; exact hJV (fun h => absurd h hne)))
      (fun _ hJS => by frecipe symdt_sym_addr_a0 nr hmNode hmPh hdag hm hsymP hJS)
  · fsteps_straight
    refine call_pool_base hPoolBase isCert hdag (fun h => bne_iff_ne.mpr h) hm ?_
    fguard_ok herr0 => hop1
    fsteps_straight; refine ld_a1 nr hmNode ?_; fguard_ok herr0 => ha1Ge2
    fsteps_straight; refine ld_a0 nr hmNode (ld_a1 nr hmNode ?_)
    have ha01Add := cpc_bv64_sw_add_toNat nr.a0 nr.a1
    fguard_ok herr0 => hpbB
    have ha01Le : nr.a0.toNat + nr.a1.toNat ≤ (rawLocalPoolLit isCert in0 cert).2.2.1 :=
      hlocNP ▸ ha01Add ▸ bv32_setWidth64_toNat locNP ▸ hpbB
    obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hm
    let wOff := (rawLocalPoolLit isCert in0 cert).2.1 / 4
    have ha1Pos : 0 < nr.a1.toNat := Nat.lt_of_lt_of_le (by decide) ha1Ge2
    fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
    refine call_rd32_at hRd32 hlpB.2.2.1 hlpB.1 (wIdx := wOff + nr.a0.toNat)
      (by dsimp only; rw [bv32_setWidth64_toNat])
      (pool_rd_bound (add_lt_of_le_lt ha1Pos ha01Le) hlpB.2.2.2.1) hmBuf ?_
    let symId := u32AtBytes (rawLocalPoolLit isCert in0 cert).1 (wOff + nr.a0.toNat)
    have hsymMod : (BitVec.ofNat 32 symId).toNat = symId := bv32_ofNat_u32_toNat _ _
    fguard_ok herr0 => hsB
    have hsymLt : symId < rawSymBound isCert in0 cert := hsymMod ▸ hsymB ▸ hsB
    have hsymP := rawDagSymMode_props hdag hSymsP hSymsC hsymLt; dsimp only at hsymP
    let symIsC := decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId)
    obtain ⟨Rsym, hmSymAll⟩ := rawDag_focus_sym hdag hsymLt hm
    have hmSym := sep_flip2 hmSymAll
    fsteps_straight
    refine wp_join2_eq (rawSymAddr in0Ptr certPtr in0 cert symId)
      (rawLocalPoolBase symIsC in0Ptr certPtr in0 cert) (fun _ => by
        let yr := rawSymRec in0 cert symId
        fsteps_straight; refine ld_yka yr hmSym ?_; fsteps_straight
        refine wp_join0_same ((yr.kind_arity &&& 0xFF#32) = 0#32 ∨
            (modeAllowDtQuant mode = true ∧
              ((yr.kind_arity &&& 0xFF#32) = 2#32 ∨ (yr.kind_arity &&& 0xFF#32) = 3#32)))
          (fun _ hskOk => by
            fsteps_straight; refine ld_a1 nr hmNode (ld_yka yr hmSym ?_); fguard_ok herr0 => harEqBv
            have hargMod : (nr.a1 - (1 : Val i32)).toNat = nr.a1.toNat - 1 := bv32_sub1_toNat ha1Ge2
            have harEq : (yr.kind_arity >>> 8).toNat = nr.a1.toNat - 1 :=
              (congrArg BitVec.toNat harEqBv).trans hargMod
            fsteps_straight; refine ld_pns hmPh (ld_yret yr hmSym ?_); fsteps_straight
            refine call_spack_at hSortPk isCert hdag rfl rfl hsymP.2.2.2.2.1 hm ?_
            fguard_ok herr0 => hretSp
            fsteps_straight; refine wp_join0_same
              ((rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat yr.ret_sort.toNat >>>
                  32) = 4#64 → yr.ret_sort.toNat = nr.sort_id.toNat)
              (fun _ hretArr => by
                have ha0LtNP : nr.a0.toNat < locNP.toNat :=
                  hlocNP.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right ha1Pos) ha01Le
                have ha0p1_32 : (nr.a0 + (1 : Val i32)).toNat = nr.a0.toNat + 1 :=
                  bv32_add1_toNat ha0LtNP locNP.isLt
                have hspan1 : (nr.a0 + (1 : Val i32)).toNat + (nr.a1.toNat - 1) ≤
                    (rawLocalPoolLit isCert in0 cert).2.2.1 := by
                  rw [ha0p1_32, Nat.add_assoc,
                    Nat.add_sub_cancel' (Nat.le_trans (by decide : 1 ≤ 2) ha1Ge2)]
                  exact ha01Le
                fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
                refine call_pool_lt_at hPoolLt hlpB.2.2.1 hlpB.1 (wOff := wOff + nr.a0.toNat + 1)
                  (by rw [ha0p1_32, Nat.add_assoc]) hargMod hspan1 hlpB.2.2.2.1 hmBuf
                  (fun rp hrp01 hrp1 => ?_)
                fguard_ok herr0 => hrpNe
                have hplt : RawPoolLt (rawLocalPoolLit isCert in0 cert).1
                    (wOff + nr.a0.toNat + 1) (nr.a1.toNat - 1) selfId.toNat :=
                  hrp1 (hrp01.resolve_left hrpNe)
                fsteps_straight; refine ld_a0 nr hmNode (ld_yoff yr hmSym ?_)
                have hptrs := sym_app_ptrs_eq' (a0 := nr.a0) (argOff := yr.arg_pool_off)
                  hlpB.2.2.1 hsymP.2.2.1
                fsteps_straight; apply wp_call_of_spec; apply hAppArgs
                have ht1 : (rawLocalPoolLit isCert in0 cert).1 =
                    (if isCert then cert else in0) := by cases isCert <;> rfl
                have hargLtMax : nr.a1.toNat - 1 < 4294967295 :=
                  Nat.lt_of_lt_of_le (Nat.sub_lt ha1Pos Nat.zero_lt_one)
                    (Nat.le_of_lt_succ nr.a1.isLt)
                have hspanApp : 4 * (wOff + nr.a0.toNat + 1 + (nr.a1.toNat - 1)) ≤
                    (rawLocalPoolLit isCert in0 cert).1.length := by
                  rw [Nat.add_assoc (wOff + nr.a0.toNat),
                    Nat.add_sub_cancel' (Nat.le_trans (by decide : 1 ≤ 2) ha1Ge2)]
                  exact pool_span_bound ha01Le hlpB.2.2.2.1
                refine ⟨isCert, symIsC, in0, cert, wOff + nr.a0.toNat + 1,
                  (rawSymPoolSlice in0 cert symId).2 / 4 + yr.arg_pool_off.toNat, R,
                  hdag, hsymP.1, hptrs.1, hptrs.2, hargMod.symm ▸ hargLtMax,
                  ht1 ▸ hargMod.symm ▸ hspanApp,
                  hsymP.2.1 ▸ hargMod.symm ▸ harEq ▸ hsymP.2.2.2.2.2.1,
                  fun j hj => ?_, hm, fun r hr01 hr1 => ?_⟩
                · have hj : j < nr.a1.toNat - 1 := hargMod ▸ hj
                  have hcidLt : u32AtBytes (if isCert then cert else in0)
                      (wOff + nr.a0.toNat + 1 + j) < selfId.toNat := ht1 ▸ hplt j hj
                  refine ⟨Nat.lt_trans hcidLt hselfLt, hprev _ hcidLt, ?_⟩
                  rw [← hsymP.2.1]; exact hsymP.2.2.2.2.2.2 j (harEq.symm ▸ hj)
                · fguard_ok herr0 => hrAppNe
                  have hspArgs := hr1 (hr01.resolve_left hrAppNe)
                  obtain ⟨RsBuf, hmSBuf, hsFit⟩ := sym_pool_buf_focus hdag hm hsymP.1 hsymP.2.1
                  let sOff := (rawSymPoolSlice in0 cert symId).2 / 4
                  fsteps_straight; refine wp_loop_inv_same (ts := [i32])
                    (fun (j, ()) => j.toNat ≤ (nr.a1 - (1 : Val i32)).toNat ∧
                      ∀ k < j.toNat,
                        let cid := u32AtBytes (rawLocalPoolLit isCert in0 cert).1
                          (wOff + nr.a0.toNat + 1 + k)
                        let domSid := u32AtBytes (rawSymPoolSlice in0 cert symId).1
                          (sOff + yr.arg_pool_off.toNat + k)
                        (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat domSid >>>
                            32) = 4#64 → (rawNodeRec in0 cert cid).sort_id.toNat = domSid)
                    (fun (j, ()) => (nr.a1 - (1 : Val i32)).toNat - j.toNat)
                    (fun _ hJ0 => by
                      fsteps_straight
                      exact hJ0 (0#32, ())
                        ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
                    (fun _ (j, ()) ⟨hjLe, harrPre⟩ ih => ?_)
                  fguard_split hjLt hjGe
                  · have hjLtArg : j.toNat < nr.a1.toNat - 1 := hargMod ▸ hjLt
                    fsteps_straight; refine ld_yoff yr hmSym ?_
                    have hsOffJ := cpc_bv64_sw_add_toNat yr.arg_pool_off j
                    fsteps_straight
                    refine call_rd32_at hRd32 hsymP.2.2.1 hsFit
                      (wIdx := sOff + yr.arg_pool_off.toNat + j.toNat)
                      (by dsimp only; rw [hsOffJ, Nat.add_assoc])
                      (pool_rd_bound (harEq.symm ▸ hjLtArg) hsymP.2.2.2.2.2.1) hmSBuf ?_
                    let domSid := u32AtBytes (rawSymPoolSlice in0 cert symId).1
                      (sOff + yr.arg_pool_off.toNat + j.toNat)
                    have hdomMod : (BitVec.ofNat 32 domSid).toNat = domSid :=
                      bv32_ofNat_u32_toNat _ _
                    have hdomLt : domSid < rawSortBound isCert in0 cert :=
                      hsymP.2.2.2.2.2.2 j.toNat (harEq.symm ▸ hjLtArg)
                    fsteps_straight; refine ld_pns hmPh ?_; fsteps_straight
                    refine call_spack_at hSortPk isCert hdag rfl hdomMod hdomLt hm ?_
                    fsteps_straight
                    let cid := u32AtBytes (rawLocalPoolLit isCert in0 cert).1
                      (wOff + nr.a0.toNat + 1 + j.toNat)
                    refine wp_join0_same
                      ((rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat domSid >>>
                          32) = 4#64 → (rawNodeRec in0 cert cid).sort_id.toNat = domSid)
                      (fun _ hjArr => by
                        have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
                          bv32_add1_toNat hjLt (nr.a1 - (1 : Val i32)).isLt
                        fsteps_straight
                        refine ih (j + 1#32, ())
                          (by
                            dsimp only; rw [hj1]
                            exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _))
                          ⟨hj1 ▸ hjLt, fun k hk => ?_⟩
                        by_cases hkj : k = j.toNat
                        · exact hkj ▸ hjArr
                        · exact harrPre k (nat_lt_of_lt_succ_ne (hj1 ▸ hk) hkj))
                      (fun _ hJDom => by
                        fguard_split _ hne4
                        · fsteps_straight; refine ld_a0 nr hmNode ?_
                          have ha0p1J := bv64_sw_add1_add_toNat nr.a0 j
                          have h1jLt : 1 + j.toNat < nr.a1.toNat := by
                            rw [Nat.add_comm]
                            exact Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) ha1Ge2) ▸
                              Nat.add_lt_add_right hjLtArg 1
                          fsteps_straight
                          refine call_rd32_at hRd32 hlpB.2.2.1 hlpB.1
                            (wIdx := wOff + nr.a0.toNat + 1 + j.toNat)
                            (by dsimp only; rw [ha0p1J, ← Nat.add_assoc, ← Nat.add_assoc])
                            (by
                              rw [Nat.add_assoc (wOff + nr.a0.toNat), Nat.add_assoc wOff]
                              exact pool_rd_bound (add_lt_of_le_lt h1jLt ha01Le) hlpB.2.2.2.1)
                            hmBuf ?_
                          have hcidMod : (BitVec.ofNat 32 cid).toNat = cid :=
                            bv32_ofNat_u32_toNat _ _
                          have hcidLtSelf : cid < selfId.toNat := hplt j.toNat hjLtArg
                          fsteps_straight
                          refine call_addr_at hAddr isCert hdag hcidMod
                            (Nat.lt_trans hcidLtSelf hselfLt) hm ?_
                          obtain ⟨Rcn, hmCn⟩ :=
                            focus_rawNodeRec hdag (Nat.lt_trans hcidLtSelf hselfLt) hm
                          let cnr := rawNodeRec in0 cert cid
                          fsteps_straight; refine ld_sid cnr hmCn ?_
                          fguard_ok herr0 => hcsidBv
                          fsteps_straight
                          exact hJDom (fun _ => (congrArg BitVec.toNat hcsidBv).trans hdomMod)
                        · fsteps_straight; exact hJDom (fun h4 => absurd h4 hne4))
                  · have hjEq : j.toNat = nr.a1.toNat - 1 := hargMod ▸ Nat.le_antisymm hjLe hjGe
                    fsteps_straight
                    refine hQ 1#64 (Or.inr rfl) fun _ =>
                      Or.inr ⟨harNe5, hop1, ha1Ge2, ha01Le, hsymLt, hskOk, harEq,
                        rawSortMatchMode_of_exact ⟨hretSp, hretArr⟩, hplt, fun k hk => ?_⟩
                    have hmatch := hspArgs k (hargMod.symm ▸ hk)
                    rw [← ht1, ← hsymP.2.1] at hmatch
                    have harrK := harrPre k (hjEq.symm ▸ hk)
                    exact rawSortMatchMode_of_exact ⟨hmatch, fun h4 => harrK (by rwa [← hmatch])⟩)
              (fun _ hJRet => by
                fguard_split _ hne4B
                · fsteps_straight; refine ld_yret yr hmSym (ld_sid nr hmNode ?_)
                  fguard_ok herr0 => hsidEq
                  fsteps_straight; exact hJRet (fun _ => congrArg BitVec.toNat hsidEq)
                · fsteps_straight; exact hJRet (fun h4 => absurd (hretSp ▸ h4) hne4B)))
          (fun _ hJSK => by
            fguard_split _ h0
            · fguard_ok herr0 => hdtNe
              have hdt : modeAllowDtQuant mode = true := bne_iff_ne.mpr hdtNe
              fguard_split _ h2
              · fguard_ok herr0 => h3; fsteps_straight; exact hJSK (Or.inr ⟨hdt, Or.inr h3⟩)
              · fsteps_straight; exact hJSK (Or.inr ⟨hdt, Or.inl h2⟩)
            · fsteps_straight; exact hJSK (Or.inl h0)))
      (fun _ hJS => by
        frecipe symdt_sym_addr_pb symId hsymMod symIsC hmPh hdag hm hsymP hPoolBase hJS)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
