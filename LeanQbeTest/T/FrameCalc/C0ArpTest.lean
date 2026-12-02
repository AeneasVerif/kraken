module

import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# framecalc v2: Bedrock2's ARP responder in C0 (memory safety + frame)

Bedrock2's `bedrock2Examples/ARPResponder` (`arp(ethbuf, len)`): check the length, the
EtherType and the ARP header fields one byte at a time, and if the packet is an IPv4-over-Ethernet
request, turn it into a reply in place (`oper := 2`, swap sender and target addresses). The address
swap is unrolled (C0 loops would need invariants). Spec: memory safety plus frame, stronger than
Bedrock2's `ensures True`: the buffer is still `bytes eth packet'` with the same length.

`fsteps` (hybrid stepper, `C0Stepper`) leaves only the eight postconditions, one per path; each
is framed by `framecalc` (witness: the last named buffer `pk`, length from the `hpk` chain). In
`sym =>` mode every goal carries its E-graph: 21 stores and 46 loads, each adding only its own
facts.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCC0ArpTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0

c0_decl! arpmod "
u64 arp(u8 *eth, u64 len) {
  u64 reply = 0ULL;
  if (len >= 42ULL) {
    u64 ethertype = ((u64)eth[12] << 8ULL) | (u64)eth[13];
    if (ethertype == 2054ULL) {
      u8 *a = eth + 14ULL;
      u64 htype = ((u64)a[0] << 8ULL) | (u64)a[1];
      u64 ptype = ((u64)a[2] << 8ULL) | (u64)a[3];
      u64 hlen = (u64)a[4];
      u64 plen = (u64)a[5];
      u64 oper = ((u64)a[6] << 8ULL) | (u64)a[7];
      if (htype == 1ULL) { if (ptype == 2048ULL) { if (hlen == 6ULL) { if (plen == 4ULL) {
      if (oper == 1ULL) {
        a[7] = (u8)2ULL;
        u8 t0 = a[8];  a[8] = a[18];  a[18] = t0;
        u8 t1 = a[9];  a[9] = a[19];  a[19] = t1;
        u8 t2 = a[10]; a[10] = a[20]; a[20] = t2;
        u8 t3 = a[11]; a[11] = a[21]; a[21] = t3;
        u8 t4 = a[12]; a[12] = a[22]; a[22] = t4;
        u8 t5 = a[13]; a[13] = a[23]; a[23] = t5;
        u8 t6 = a[14]; a[14] = a[24]; a[24] = t6;
        u8 t7 = a[15]; a[15] = a[25]; a[25] = t7;
        u8 t8 = a[16]; a[16] = a[26]; a[26] = t8;
        u8 t9 = a[17]; a[17] = a[27]; a[27] = t9;
        reply = 1ULL;
      } } } } }
    }
  }
  return reply;
}
"

-- regression gates (§14): whole proof, and per step (the largest step is about 2M heartbeats;
-- a growing per-step cost was the exponential-proof bug)
fc_budget 95000 in
set_option fstep.stepBudget 4000 in
theorem arp_safe (Γ : Env) (X : XPost) (eth len : BitVec 64) (packet : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : packet.length = len.toNat)
    (hm : (bytes eth packet ⋆ R) m) :
    Func.wp Γ arp_body (eth, len, ()) m
      (fun _ m' => ∃ packet' : List UInt8, packet'.length = packet.length ∧
        (bytes eth packet' ⋆ R) m') X := by
  sym =>
  fsteps
  all_goals framecalc

#eval Lean.collectAxioms ``arp_safe

theorem bytes_slice_chain_framecalc (a : BitVec 64) (xs p0 p1 p2 : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h0 : p0 = xs.take 4 ++ List.replicate 4 (0 : UInt8) ++ xs.drop 8)
    (h1 : p1 = p0.set (8 / 8) (42 : UInt8))
    (h2 : p2 = p1.set 2 (7 : UInt8))
    (hm : (bytes a p2 ⋆ R) m) :
    (bytes a
      (((xs.take 4 ++ List.replicate 4 (0 : UInt8) ++ xs.drop 8).set 1 42).set 2 7) ⋆
        R) m := by
  have _ := And.intro h0 (And.intro h1 h2)
  framecalc

theorem fold_pk_slice_chain (xs p0 p1 p2 : List UInt8)
    (h0 : p0 = xs.take 4 ++ List.replicate 4 (0 : UInt8) ++ xs.drop 8)
    (h1 : p1 = p0.set (8 / 8) (42 : UInt8))
    (h2 : p2 = p1.set 2 (7 : UInt8)) :
    p2 = ((xs.take 4 ++ List.replicate 4 (0 : UInt8) ++ xs.drop 8).set 1 42).set 2 7 := by
  have _ := And.intro h0 (And.intro h1 h2)
  fold_pk
  rfl

set_option framecalc.foldPk true in
fc_budget 95000 in
set_option fstep.stepBudget 4000 in
theorem arp_safe_foldPk_compat (Γ : Env) (X : XPost) (eth len : BitVec 64)
    (packet : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : packet.length = len.toNat) (hm : (bytes eth packet ⋆ R) m) :
    Func.wp Γ arp_body (eth, len, ()) m
      (fun _ m' => ∃ packet' : List UInt8, packet'.length = packet.length ∧
        (bytes eth packet' ⋆ R) m') X := by
  sym =>
  fsteps
  all_goals framecalc

open Lean in
run_meta do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name := #[
    ``arp_safe,
    ``bytes_slice_chain_framecalc,
    ``fold_pk_slice_chain,
    ``arp_safe_foldPk_compat
  ]
  for nm in targets do
    let axs ← Lean.collectAxioms nm
    for ax in axs do
      if !allowed.contains ax then
        throwError "unexpected axiom `{ax}` in `{nm}`"

end FCC0ArpTest
