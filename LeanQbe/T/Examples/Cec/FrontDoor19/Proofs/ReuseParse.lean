/-
  FrontDoor19/Proofs/ReuseParse.lean — FrameCalc V2 WP proofs of
  `fd_parse_latches` and `fd_parse_outs` against `Fd19InitOk`.

  Reuses `fd_parse_latches_body`, `fd_parse_outs_body`, `fd_pnum_wp`, `fd_pch_wp`,
  and `FrontDoor.Proofs.Common` / `FrontDoor19.Proofs.Common` lemmas while
  substituting `Fd19InitOk` (`parseAigerHdr19`) bounds in place of `FdInitOk`.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.ParseAiger
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Common
import LeanQbe.T.Logic.FrameCalc.C0Stepper

set_option autoImplicit false
set_option framecalc.check true

@[expose] public section

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Proofs

open LeanQbe.T LeanQbe.T.Examples.Cec.Spec LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open FC.C0Stepper

/-! ## Shared separation-logic, BitVec, and join helpers -/

theorem liftCmp_ult_i32 (a b : BitVec 32) :
    liftCmp (fun {_} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i32 a b = decide (a < b) := rfl

theorem liftCmp_ugt_i32 (a b : BitVec 32) :
    liftCmp (fun {_} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i32 a b = decide (b < a) := rfl

theorem liftCmp_eq_i32 (a b : BitVec 32) :
    liftCmp (fun {_} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i32 a b = (a == b) := rfl

theorem liftCmp_ne_i32 (a b : BitVec 32) :
    liftCmp (fun {_} => CmpOp.ne.evalBits) CmpOp.ne.evalBool i32 a b = !(a == b) := rfl

private theorem liftCmp_uge_i64 (a b : BitVec 64) :
    liftCmp (fun {_} => CmpOp.uge.evalBits) CmpOp.uge.evalBool i64 a b = decide (b ≤ a) := rfl

theorem lift2_add64 (a b : BitVec 64) :
    lift2 (fun {_} x1 x2 => x1 + x2) (fun x1 x2 => x1 ^^ x2) i64 a b = a + b := rfl

theorem lift2_add32 (a b : BitVec 32) :
    lift2 (fun {_} x1 x2 => x1 + x2) (fun x1 x2 => x1 ^^ x2) i32 a b = a + b := rfl

theorem lift2_mul64 (a b : BitVec 64) :
    lift2 (fun {_} x1 x2 => x1 * x2) (fun x1 x2 => x1 && x2) i64 a b = a * b := rfl

theorem lift2_mul32 (a b : BitVec 32) :
    lift2 (fun {_} x1 x2 => x1 * x2) (fun x1 x2 => x1 && x2) i32 a b = a * b := rfl

private theorem zext8_32_eq_iff (a b : BitVec 8) :
    (BitVec.setWidth 32 a == BitVec.setWidth 32 b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have h1 : (BitVec.setWidth 32 a == BitVec.setWidth 32 b) = false := by
      refine beq_false_of_ne fun heq => h ?_
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat heq
      have ha : a.toNat < 2 ^ 32 := Nat.lt_trans a.isLt (by decide)
      have hb : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide)
      simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
    rw [h1]
    exact (beq_false_of_ne h).symm

private theorem u8_beq_eq_bv (b : UInt8) (v : BitVec 8) :
    (BitVec.ofNat 8 b.toNat == v) = (b == UInt8.ofBitVec v) := by
  cases b with
  | ofBitVec bv =>
    have hNat : ({ toBitVec := bv } : UInt8).toNat = bv.toNat := rfl
    have h1 : BitVec.ofNat 8 bv.toNat = bv := by simp
    rw [hNat, h1]
    rfl

theorem wp_join1 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Mem 64 → Prop)
    (hBody : ∀ Js (xs : Tup Val ts) (ml : Mem 64),
      P xs ml → wp Γ Q X ((bodies Js).get Member.here xs) ml)
    (hEntry : ∀ J : Cont ts, (∀ (xs : Tup Val ts) (ml : Mem 64), P xs ml → J xs ml) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group bodies entry) m := by
  refine wp_join_multi (Specs := (P, ())) ?_ ?_
  · intro Js ts' i xs ml hP
    cases i with
    | here => exact hBody Js xs ml hP
    | there i' => cases i'
  · intro ⟨J, _⟩ hJ
    exact hEntry J fun xs ml hP => hJ Member.here xs ml hP

theorem wp_join_fd {Γ : Env} {rs : List Ty} (t : Ty)
    {Q : Post rs} {X : XPost} {m : Mem 64} {cxPtr : BitVec 64} {isImpl32 : BitVec 32}
    {off0 off1 : BitVec 64} {v0 v1 : Val t} {hEq : Ty.bool = i32.mask}
    (hL0 : loadVal m t (cxPtr + off0) = some v0)
    (hL1 : loadVal m t (cxPtr + off1) = some v1)
    {body : Tup Val [t] → Expr Val Cont rs}
    (hK : ∀ (v : Val t),
      v = (if (isImpl32 == 0#32) = true then v0 else v1) →
      wp Γ Q X (body (v, ())) m) :
    wp Γ Q X
      (Expr.group
        (fun (_ : Tup Cont [[t]]) => Blocks.cons body Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool hEq,
                      args := (Arg.var isImpl32, Arg.imm 0, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var cxPtr, Arg.imm off0, ()) } fun pa =>
                Expr.load t (Arg.var pa.fst) fun ld => Expr.jump Js.fst (Arg.var ld, ()))
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var cxPtr, Arg.imm off1, ()) } fun pa =>
                Expr.load t (Arg.var pa.fst) fun ld => Expr.jump Js.fst (Arg.var ld, ()))))
      m := by
  apply wp_join1 (ts := [t])
    (P := fun res ml => ml = m ∧ res = (if (isImpl32 == 0#32) = true then v0 else v1, ()))
  · intro _ ⟨v, _⟩ ml ⟨_, hv⟩
    subst ml
    simp only [Blocks.get]
    exact hK v (Prod.mk.inj hv).1
  · intro J hJ
    apply wp_let_cmp (hm := hEq); · rfl
    rw [liftCmp_eq_i32, wp_jnz]; constructor
    · intro hT
      have hTT : (isImpl32 == 0#32) = true := by simpa [Arg.val] using hT
      rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply wp_load_of (t := t) hL0
      rw [wp_jump]; dsimp only [vals]; exact hJ _ _ ⟨rfl, by simp [hTT]⟩
    · intro hF
      have hFF : (isImpl32 == 0#32) = false := by simpa [Arg.val] using hF
      rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply wp_load_of (t := t) hL1
      rw [wp_jump]; dsimp only [vals]; exact hJ _ _ ⟨rfl, by simp [hFF]⟩

private theorem load_bytesMem_at {base : BitVec 64} {bs : List UInt8} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hl : bs.length ≤ 2 ^ 64)
    (hm : (bytesMem base bs ⋆ R) m) :
    loadVal m i8 (base + BitVec.ofNat 64 i) = some (BitVec.ofNat 8 bs[i].toNat) :=
  load_bytes_at hi hl (bytesMem_to_bytes_frame hl hm)

def fd19ArenaCore (s : FdCtxState) (cxPtr : BitVec 64)
    (cec2Bs : List UInt8) (piVal r1Latch : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  bytesMem s.work_ptr cec2Bs ⋆
  region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length)
    (align8Nat s.cec2_len.toNat - cec2Bs.length) ⋆
  array (t := i32) s.pi_val piVal ⋆
  region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat))
    (align8Nat (4 * s.I0.toNat) - 4 * s.I0.toNat) ⋆
  array (t := i32) s.remap1_latch r1Latch ⋆
  region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat))
    (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
  region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat))
    (align8Nat (4 * s.L0.toNat) - 4 * s.L0.toNat) ⋆
  region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat))
    (align8Nat (4 * s.O0.toNat) - 4 * s.O0.toNat) ⋆
  region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat))
    (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
  region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat))
    (align8Nat (4 * s.O0.toNat) - 4 * s.O1.toNat) ⋆
  region
    (BitVec.ofNat 64
      (s.work_ptr.toNat + align8Nat s.cec2_len.toNat +
        align8Nat (4 * s.I0.toNat) + align8Nat (4 * s.L1.toNat) +
        align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
        align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat)))
    (cxPtr.toNat -
      (s.work_ptr.toNat + align8Nat s.cec2_len.toNat +
        align8Nat (4 * s.I0.toNat) + align8Nat (4 * s.L1.toNat) +
        align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
        align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat))) ⋆
  region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
    (s.work_ptr.toNat + s.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆
  R

theorem fd19Arena_unpack {s : FdCtxState} {cxPtr : BitVec 64}
    {aig0Bs aig1Bs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m) :
    (fdCtxMem cxPtr s ⋆ (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.out0 out0 ⋆
      array (t := i32) s.lnxt1 lnxt1 ⋆ array (t := i32) s.out1 out1 ⋆
      fd19ArenaCore s cxPtr cec2Bs piVal r1Latch R)) m := by
  dsimp only [fdArenaMem, fd19ArenaCore] at hm ⊢
  framecalc

theorem fd19Arena_pack {s s' : FdCtxState} {cxPtr : BitVec 64}
    {aig0Bs aig1Bs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hSame :
      s'.work_ptr = s.work_ptr ∧ s'.work_cap = s.work_cap ∧ s'.cec2_len = s.cec2_len ∧
      s'.pi_val = s.pi_val ∧ s'.remap1_latch = s.remap1_latch ∧
      s'.lnxt0 = s.lnxt0 ∧ s'.out0 = s.out0 ∧ s'.lnxt1 = s.lnxt1 ∧ s'.out1 = s.out1 ∧
      s'.I0 = s.I0 ∧ s'.L0 = s.L0 ∧ s'.O0 = s.O0 ∧ s'.L1 = s.L1 ∧ s'.O1 = s.O1)
    (hm : (fdCtxMem cxPtr s' ⋆ (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      array (t := i32) s.lnxt0 lnxt0 ⋆ array (t := i32) s.out0 out0 ⋆
      array (t := i32) s.lnxt1 lnxt1 ⋆ array (t := i32) s.out1 out1 ⋆
      fd19ArenaCore s cxPtr cec2Bs piVal r1Latch R)) m) :
    (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      fdArenaMem s' cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m := by
  rcases hSame with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  dsimp only [fdArenaMem]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  dsimp only [fd19ArenaCore] at hm
  framecalc

theorem fd19_hdr_bounds_of_initOk {s : FdCtxState} {cxPtr : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19} {rm : RMap}
    (h : Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm) :
    hdr0.M ≤ aigerMaxM ∧ hdr1.M ≤ aigerMaxM ∧
    hdr0.M = hdr0.I + hdr0.L + hdr0.A ∧ hdr1.M = hdr1.I + hdr1.L + hdr1.A ∧
    hdr0.O < 2 ^ 32 ∧ hdr1.O < 2 ^ 32 ∧
    s.aig0_len.toNat = aig0Bs.length ∧ s.aig1_len.toNat = aig1Bs.length ∧
    s.aig0_ptr.toNat + s.aig0_len.toNat < 2 ^ 64 ∧
    s.aig1_ptr.toNat + s.aig1_len.toNat < 2 ^ 64 ∧
    s.M0.toNat = hdr0.M ∧ s.I0.toNat = hdr0.I ∧ s.L0.toNat = hdr0.L ∧ s.O0.toNat = hdr0.O ∧
    s.M1.toNat = hdr1.M ∧ s.I1.toNat = hdr1.I ∧ s.L1.toNat = hdr1.L ∧ s.O1.toNat = hdr1.O ∧
    lnxt0.length = hdr0.L ∧ out0.length = hdr0.O ∧
    lnxt1.length = hdr1.L ∧ out1.length = hdr1.O := by
  rcases h with ⟨hPos0, hPos1, _hC0, _hC1, _hRm, _hIEq, _hOEq, _hOBnd,
    hM0, hI0, hL0, hO0, _hA0, hM1, hI1, hL1, hO1, _hA1,
    _hNF, _hNM, _hPC, _hPM, _hGM, _hOM, _hOMB, _hNds, _hCL, _hC2,
    _hPV, _hR1, hLn0, hOut0, hLn1, hOut1, hWf⟩
  rcases hPos0 with ⟨_, hHdr0⟩
  rcases hPos1 with ⟨_, hHdr1⟩
  have hP0 := parseAigerHdr19_props hHdr0
  have hP1 := parseAigerHdr19_props hHdr1
  rcases hP0 with ⟨hM0Le, hM0Eq, hO0Lt, _⟩
  rcases hP1 with ⟨hM1Le, hM1Eq, hO1Lt, _⟩
  rcases hWf with ⟨hL0Len, hL1Len, _, _, _, hB0, hB1, _⟩
  exact ⟨hM0Le, hM1Le, hM0Eq, hM1Eq, hO0Lt, hO1Lt, hL0Len, hL1Len, hB0, hB1,
    hM0, hI0, hL0, hO0, hM1, hI1, hL1, hO1, hLn0, hOut0, hLn1, hOut1⟩

private theorem bv32_two_mul_add_one {M : BitVec 32} {mNat : Nat}
    (hM : M.toNat = mNat) (hLe : mNat ≤ aigerMaxM) :
    (2#32 * M + 1#32).toNat = 2 * mNat + 1 ∧ 2 * mNat + 1 < 2 ^ 32 := by
  have hBound : 2 * mNat + 1 < 2 ^ 32 := by unfold aigerMaxM at hLe; omega
  have h1 : (2#32 * M + 1#32).toNat = (2 * M.toNat + 1) % 2 ^ 32 := by
    simp [BitVec.toNat_add, BitVec.toNat_mul, Nat.add_mod, Nat.mul_mod]
  rw [h1, hM, Nat.mod_eq_of_lt hBound]
  exact ⟨rfl, hBound⟩

private theorem bv32_two_mul_I_add_one_add_idx {I idx : BitVec 32} {iNat idxNat : Nat}
    (hI : I.toNat = iNat) (hIdx : idx.toNat = idxNat) (hBound : iNat + 1 + idxNat < 2 ^ 31) :
    (2#32 * (I + 1#32 + idx)).toNat = 2 * (iNat + 1 + idxNat) := by
  have h1 :
      (2#32 * (I + 1#32 + idx)).toNat = (2 * ((I.toNat + 1 + idx.toNat) % 2 ^ 32)) % 2 ^ 32 := by
    simp [BitVec.toNat_mul, BitVec.toNat_add, Nat.add_mod, Nat.mul_mod]
  rw [h1, hI, hIdx]
  have hlt1 : iNat + 1 + idxNat < 2 ^ 32 := by omega
  have hlt2 : 2 * (iNat + 1 + idxNat) < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]

/-! ## `fd19_parse_outs_wp` -/

private structure OutsLoopSt where
  pCur : BitVec 64
  idx : BitVec 32
  bPrev : Bool
  litPrev : BitVec 32
  idxNat : Nat
  acc : Array UInt32
  curOut : List (BitVec 32)

private theorem fd19_parse_outs_loop_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec)
    (cxPtr bufPtr bufLen initPos arrPtr : BitVec 64)
    (isImpl32 obuf32 m2p1 : BitVec 32)
    (aigBs : List UInt8) (initOut : List (BitVec 32)) (s : FdCtxState)
    (hdrM hdrO : Nat) (Rloop : Mem 64 → Prop)
    (hBufLen : bufLen.toNat = aigBs.length)
    (hBufBound : bufPtr.toNat + bufLen.toNat < 2 ^ 64)
    (hO : obuf32.toNat = hdrO)
    (hM2p1 : m2p1.toNat = 2 * hdrM + 1)
    (hInitLen : initOut.length = hdrO)
    (Q : Post [Ty.bool]) (X : XPost) (m0 : Mem 64)
    (hm0 : (bytesMem bufPtr aigBs ⋆ array (t := i32) arrPtr initOut ⋆ fdCtxMem cxPtr s ⋆ Rloop) m0)
    (hPost : ∀ (ok : Bool) (s' : FdCtxState) (out' : List (BitVec 32)) (m' : Mem 64),
      (ok = true → ∃ arr posEnd,
        parseAigOutsAux aigBs hdrM hdrO initPos.toNat #[] = some (arr, posEnd) ∧
        s' = (if (isImpl32 == 0#32) = true
              then { s with pos0 := BitVec.ofNat 64 posEnd }
              else { s with pos1 := BitVec.ofNat 64 posEnd }) ∧
        out' = List.map UInt32.toBitVec arr.toList) →
      (ok = false → s' = s) →
      out'.length = hdrO →
      (bytesMem bufPtr aigBs ⋆ array (t := i32) arrPtr out' ⋆ fdCtxMem cxPtr s' ⋆ Rloop) m' →
      Q (ok, ()) m') :
    wp Γ Q X
      (Expr.group
        (fun (Js : Tup Cont [[i64, i32, Ty.bool, i32]]) =>
          Blocks.cons (fun (p_9 : Tup Val [i64, i32, Ty.bool, i32]) =>
          Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by simp),
                      args := (Arg.var p_9.snd.fst, Arg.var obuf32, ()) } fun p_10 =>
          Expr.jnz (Arg.var p_10.fst)
            (Expr.call "fd_pnum" (as := [i64, i64, i64])
              (Arg.var bufPtr, Arg.var bufLen, Arg.var p_9.fst, ())
              fun (p : Tup Val [Ty.bool, i64, i32]) =>
              Expr.jnz (Arg.var p.fst)
                (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by simp),
                             args := (Arg.var p.snd.snd.fst, Arg.var m2p1, ()) } fun p_11 =>
                  Expr.jnz (Arg.var p_11.fst)
                    (Expr.ret (Arg.imm false, ()))
                    (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 10, ()) }
                      fun p_12 =>
                      Expr.call "fd_pch" (as := [i64, i64, i64, i8])
                        (Arg.var bufPtr, Arg.var bufLen, Arg.var p.snd.fst, Arg.var p_12.fst, ())
                        fun (p_13 : Tup Val [Ty.bool, i64]) =>
                        Expr.jnz (Arg.var p_13.fst)
                          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                       args := (Arg.var p_9.snd.fst, ()) } fun p_14 =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var p_14.fst, Arg.imm 4, ()) } fun p_15 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var arrPtr, Arg.var p_15.fst, ()) } fun p_16 =>
                                Expr.store (Arg.var p.snd.snd.fst) (Arg.var p_16.fst)
                                  (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                               args := (Arg.var p_9.snd.fst, Arg.imm 1, ()) }
                                    fun p_17 =>
                                    Expr.jump Js.fst (Arg.var p_13.snd.fst, Arg.var p_17.fst,
                                      Arg.var p_13.fst, Arg.var p.snd.snd.fst, ())))
                          (Expr.ret (Arg.imm false, ()))))
                (Expr.ret (Arg.imm false, ())))
            (Expr.group
              (fun (_ : Tup Cont [[]]) =>
                Blocks.cons (fun _ => Expr.ret (Arg.imm true, ())) Blocks.nil)
              fun Js =>
              Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by simp),
                          args := (Arg.var isImpl32, Arg.imm 0, ()) } fun p_11 =>
                Expr.jnz (Arg.var p_11.fst)
                  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var cxPtr, Arg.imm 16, ()) } fun p =>
                    Expr.store (Arg.var p_9.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
                  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var cxPtr, Arg.imm 40, ()) } fun p =>
                    Expr.store (Arg.var p_9.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))))
          Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var initPos, Arg.imm 0, Arg.imm false, Arg.imm 0, ()))
      m0 := by
  let proj : OutsLoopSt → Tup Val [i64, i32, Ty.bool, i32] :=
    fun st => (st.pCur, st.idx, st.bPrev, st.litPrev, ())
  let μ : OutsLoopSt → Nat := fun st => hdrO - st.idxNat
  let Inv : OutsLoopSt → Mem 64 → Prop := fun st ml =>
    st.idx.toNat = st.idxNat ∧
    st.idxNat ≤ hdrO ∧
    st.acc.size = st.idxNat ∧
    st.curOut.length = hdrO ∧
    (∀ k, k < st.idxNat → st.curOut.getD k 0#32 = (st.acc.getD k 0).toBitVec) ∧
    parseAigOutsAux aigBs hdrM hdrO initPos.toNat #[] =
      parseAigOutsAux aigBs hdrM (hdrO - st.idxNat) st.pCur.toNat st.acc ∧
    (bytesMem bufPtr aigBs ⋆ array (t := i32) arrPtr st.curOut ⋆ fdCtxMem cxPtr s ⋆ Rloop) ml
  apply wp_while_record_mem proj μ Inv
  · intro J hJ
    rw [wp_jump]
    apply hJ ⟨initPos, 0#32, false, 0#32, 0, #[], initOut⟩
    refine ⟨by simp, Nat.zero_le _, by simp, hInitLen, fun _ hk => absurd hk (Nat.not_lt_zero _),
      by simp, hm0⟩
  · intro J st ml hInv hRec
    rcases hInv with ⟨hIdxEq, hIdxLe, hAccSz, hCurLen, hPref, hEqParse, hml⟩
    simp only [Blocks.get]
    dsimp only [proj]
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_ult_i32, wp_jnz]; constructor
    · intro hUlt
      have hUltNat : st.idxNat < hdrO := by
        dsimp only [Arg.val] at hUlt
        have hB : st.idx < obuf32 := of_decide_eq_true hUlt
        have := BitVec.lt_def.mp hB
        simpa [hIdxEq, hO] using this
      apply wp_call_of_spec
      apply hPnum
      refine ⟨aigBs, (array (t := i32) arrPtr st.curOut ⋆ fdCtxMem cxPtr s ⋆ Rloop),
        Nat.le_of_eq hBufLen, hBufBound, ?_, ?_⟩
      · dsimp only [Arg.val]; framecalc
      intro okNum pos1 lit hNumOk _
      rw [wp_jnz]; constructor
      · intro hOkNumTrue
        subst hOkNumTrue
        have hParseDec : parseDec aigBs st.pCur.toNat = some (⟨lit⟩, pos1.toNat) := by
          have := hNumOk rfl
          dsimp only [Arg.val] at this
          rwa [hBufLen, List.take_length] at this
        apply wp_let_cmp (hm := rfl); · rfl
        rw [liftCmp_ugt_i32, wp_jnz]; constructor
        · intro _
          rw [wp_ret]
          exact hPost false s st.curOut ml (fun h => by cases h) (fun _ => rfl) hCurLen hml
        · intro hNotUgt
          have hLitLe : ¬ (2 * hdrM + 1 < lit.toNat) := by
            dsimp only [Arg.val] at hNotUgt
            have hLe : lit ≤ m2p1 := BitVec.not_lt.mp (of_decide_eq_false hNotUgt)
            have := BitVec.le_def.mp hLe
            omega
          rw [wp_let_trunc_eq]; refine ⟨by decide, ?_⟩
          apply wp_call_of_spec
          apply hPch
          refine ⟨aigBs, (array (t := i32) arrPtr st.curOut ⋆ fdCtxMem cxPtr s ⋆ Rloop),
            Nat.le_of_eq hBufLen, hBufBound, ?_, ?_⟩
          · dsimp only [Arg.val]; framecalc
          intro okCh pos2 hChOk _
          rw [wp_jnz]; constructor
          · intro hOkChTrue
            subst hOkChTrue
            have hParseCh : parseCh aigBs pos1.toNat 10 = some pos2.toNat := by
              have := hChOk rfl
              dsimp only [Arg.val] at this
              simpa [hBufLen, List.take_length] using this
            rw [wp_let_zext_eq]; refine ⟨by decide, ?_⟩
            rw [wp_let_mul_eq, lift2_mul64]; dsimp only [Arg.val]
            rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val]
            have hmlArr : (array (t := i32) arrPtr st.curOut ⋆
                (bytesMem bufPtr aigBs ⋆ fdCtxMem cxPtr s ⋆ Rloop)) ml := by
              framecalc
            have hStIdxLt : st.idx.toNat < st.curOut.length := by omega
            have hStore := c0_store_array32_u32 lit hmlArr hStIdxLt
            refine ⟨hStore.1, ?_⟩
            have hm1 : (bytesMem bufPtr aigBs ⋆
                array (t := i32) arrPtr (st.curOut.set st.idxNat lit) ⋆
                fdCtxMem cxPtr s ⋆ Rloop)
                (storeMem ml i32 (arrPtr + BitVec.setWidth 64 st.idx * 4#64) lit) := by
              have hS2 := hStore.2
              rw [hIdxEq] at hS2
              framecalc
            rw [wp_let_add_eq, lift2_add32]; dsimp only [Arg.val]
            rw [wp_jump]; dsimp only [vals, Arg.val]
            have hIdxNextNat : (st.idx + 1#32).toNat = st.idxNat + 1 := by
              have hlt : st.idxNat + 1 < 2 ^ 32 := by omega
              simp [BitVec.toNat_add, hIdxEq, Nat.mod_eq_of_lt hlt]
            have hkEq : hdrO - st.idxNat = (hdrO - (st.idxNat + 1)).succ := by omega
            have hEqParse' : parseAigOutsAux aigBs hdrM hdrO initPos.toNat #[] =
                parseAigOutsAux aigBs hdrM (hdrO - (st.idxNat + 1)) pos2.toNat
                  (st.acc.push ⟨lit⟩) := by
              rw [hEqParse, hkEq, parseAigOutsAux.eq_2]
              simp [hParseDec, hLitLe, hParseCh]
            apply hRec ⟨pos2, st.idx + 1#32, true, lit, st.idxNat + 1,
                st.acc.push ⟨lit⟩, st.curOut.set st.idxNat lit⟩ _
              (by dsimp [μ]; omega)
            refine ⟨hIdxNextNat, hUltNat, by simp [hAccSz], by simp [hCurLen],
              latch_prefix_push (hCurLen ▸ hUltNat) hAccSz hPref, hEqParse', hm1⟩
          · intro _
            rw [wp_ret]
            exact hPost false s st.curOut ml (fun h => by cases h) (fun _ => rfl) hCurLen hml
      · intro _
        rw [wp_ret]
        exact hPost false s st.curOut ml (fun h => by cases h) (fun _ => rfl) hCurLen hml
    · intro hNotUlt
      have hIdxEqO : st.idxNat = hdrO := by
        dsimp only [Arg.val] at hNotUlt
        have hGe : obuf32 ≤ st.idx := BitVec.not_lt.mp (of_decide_eq_false hNotUlt)
        have hGeNat := BitVec.le_def.mp hGe
        omega
      apply wp_join1 (ts := []) (P := fun _ mf =>
        ∃ s',
          s' = (if (isImpl32 == 0#32) = true
                then { s with pos0 := st.pCur }
                else { s with pos1 := st.pCur }) ∧
          (bytesMem bufPtr aigBs ⋆ array (t := i32) arrPtr st.curOut ⋆
            fdCtxMem cxPtr s' ⋆ Rloop) mf)
      · intro _ _ mf ⟨s', hs', hmf⟩
        simp only [Blocks.get]
        rw [wp_ret]
        apply hPost true s' st.curOut mf
        · intro _
          have hAuxZero : parseAigOutsAux aigBs hdrM hdrO initPos.toNat #[] =
              some (st.acc, st.pCur.toNat) := by
            rw [hEqParse]
            have hz : hdrO - st.idxNat = 0 := by omega
            rw [hz, parseAigOutsAux.eq_1]
          refine ⟨st.acc, st.pCur.toNat, hAuxZero, ?_, ?_⟩
          · simp [hs', BitVec.ofNat_toNat]
          · exact list_eq_map_toBitVec_of_prefix hCurLen (by simp [hAccSz, hIdxEqO])
              (fun k hk => hPref k (by omega))
        · intro hFalse; cases hFalse
        · exact hCurLen
        · exact hmf
      · intro Jexit hJexit
        apply wp_let_cmp (hm := rfl); · rfl
        rw [liftCmp_eq_i32, wp_jnz]; constructor
        · intro hG
          have hGT : (isImpl32 == 0#32) = true := by simpa [Arg.val] using hG
          rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val]
          have hmlCtx : (fdCtxMem cxPtr s ⋆
              (bytesMem bufPtr aigBs ⋆ array (t := i32) arrPtr st.curOut ⋆ Rloop)) ml := by
            framecalc
          have hStore := store_fd_u64 2 (by decide) 16 rfl hmlCtx
            st.pCur { s with pos0 := st.pCur } rfl rfl
          refine ⟨hStore.1, ?_⟩
          rw [wp_jump]; dsimp only [vals, Arg.val]
          refine hJexit () _ ⟨{ s with pos0 := st.pCur }, by simp [hGT], ?_⟩
          have hS2 := hStore.2
          framecalc
        · intro hNotG
          have hGF : (isImpl32 == 0#32) = false := by simpa [Arg.val] using hNotG
          rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val]
          have hmlCtx : (fdCtxMem cxPtr s ⋆
              (bytesMem bufPtr aigBs ⋆ array (t := i32) arrPtr st.curOut ⋆ Rloop)) ml := by
            framecalc
          have hStore := store_fd_u64 5 (by decide) 40 rfl hmlCtx
            st.pCur { s with pos1 := st.pCur } rfl rfl
          refine ⟨hStore.1, ?_⟩
          rw [wp_jump]; dsimp only [vals, Arg.val]
          refine hJexit () _ ⟨{ s with pos1 := st.pCur }, by simp [hGF], ?_⟩
          have hS2 := hStore.2
          framecalc

theorem fd19_parse_outs_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fd19ParseOutsSpec xs m Q X → Func.wp Γ fd_parse_outs_body xs m Q X := by
  intro ⟨cxPtr, isImpl32, ()⟩ m Q X hSpec
  rcases hSpec with ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1,
    hdr0, hdr1, rm, R, hInit, hm, hQ⟩
  rcases fd19_hdr_bounds_of_initOk hInit with ⟨hM0Le, hM1Le, _hM0Eq, _hM1Eq, _hO0Lt, _hO1Lt,
    hAig0Len, hAig1Len, hB0, hB1,
    hM0, _hI0, _hL0, hO0, hM1, _hI1, _hL1, hO1, _hLn0, hOut0, _hLn1, hOut1⟩
  have hmCtxReal := fd19Arena_unpack hm
  unfold Func.wp fd_parse_outs_body
  apply wp_join1 (ts := [i64]) (P := fun res ml => ml = m ∧ res =
    (if (isImpl32 == 0#32) = true then s.aig0_ptr else s.aig1_ptr, ()))
  · intro _ ⟨bufPtr, _⟩ ml ⟨_, hv⟩; subst ml
    simp only [Blocks.get]
    have hBufEq := Prod.mk.inj hv |>.1; subst hBufEq
    refine wp_join_fd i64 (load_fd_u64 1 (by decide) 8 rfl hmCtxReal)
      (load_fd_u64 4 (by decide) 32 rfl hmCtxReal) ?_
    intro bufLen hLenEq; subst hLenEq
    refine wp_join_fd i64 (load_fd_u64 2 (by decide) 16 rfl hmCtxReal)
      (load_fd_u64 5 (by decide) 40 rfl hmCtxReal) ?_
    intro initPos hPosEq; subst hPosEq
    refine wp_join_fd i32 (load_fd_u32 3 (by decide) 148 rfl hmCtxReal)
      (load_fd_u32 8 (by decide) 168 rfl hmCtxReal) ?_
    intro obuf32 hOEq; subst hOEq
    refine wp_join_fd i32 (load_fd_u32 0 (by decide) 136 rfl hmCtxReal)
      (load_fd_u32 5 (by decide) 156 rfl hmCtxReal) ?_
    intro mbuf32 hMEq; subst hMEq
    rw [wp_let_mul_eq, lift2_mul32]; dsimp only [Arg.val, Ty.hasFloat]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [wp_let_add_eq, lift2_add32]; dsimp only [Arg.val, Ty.hasFloat]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine wp_join_fd i64 (load_fd_u64 14 (by decide) 112 rfl hmCtxReal)
      (load_fd_u64 16 (by decide) 128 rfl hmCtxReal) ?_
    intro arrPtr hArrEq; subst hArrEq
    by_cases hG : (isImpl32 == 0#32) = true
    · simp only [hG, ↓reduceIte]
      have hM2p1 := bv32_two_mul_add_one hM0 hM0Le
      let R0 : Mem 64 → Prop :=
        bytesMem s.aig1_ptr aig1Bs ⋆ array (t := i32) s.lnxt0 lnxt0 ⋆
        array (t := i32) s.lnxt1 lnxt1 ⋆ array (t := i32) s.out1 out1 ⋆
        fd19ArenaCore s cxPtr cec2Bs piVal r1Latch R
      have hmLoop0 : (bytesMem s.aig0_ptr aig0Bs ⋆ array (t := i32) s.out0 out0 ⋆
          fdCtxMem cxPtr s ⋆ R0) m := by
        dsimp only [R0]; framecalc
      refine fd19_parse_outs_loop_wp Γ hPch hPnum cxPtr s.aig0_ptr s.aig0_len s.pos0 s.out0
        isImpl32 s.O0 (2#32 * s.M0 + 1#32) aig0Bs out0 s hdr0.M hdr0.O R0
        hAig0Len hB0 hO0 hM2p1.1 hOut0 Q X m hmLoop0 ?_
      intro ok s' out' m' hT hF hLen' hm'
      refine hQ ok s' out' out1 m' ?_ hF hLen' hOut1 ?_
      · intro hOk
        rcases hT hOk with ⟨arr, posEnd, hAux, hs', hOutEq⟩
        simp only [hG, ↓reduceIte]
        exact ⟨arr, posEnd, hAux, by simpa [hG] using hs', hOutEq, trivial⟩
      · by_cases hOk : ok = true
        · rcases hT hOk with ⟨_, _, _, hs', _⟩
          simp only [hG, ↓reduceIte] at hs'
          rw [hs'] at hm' ⊢
          refine fd19Arena_pack (s := s) ?_ ?_
          · simp
          · dsimp only [R0] at hm'; framecalc
        · have hOkF : ok = false := Bool.eq_false_iff.mpr hOk
          rw [hF hOkF] at hm' ⊢
          refine fd19Arena_pack (s := s) ?_ ?_
          · simp
          · dsimp only [R0] at hm'; framecalc
    · have hGF : (isImpl32 == 0#32) = false := Bool.eq_false_iff.mpr hG
      simp only [hGF, Bool.false_eq_true, ↓reduceIte]
      have hM2p1 := bv32_two_mul_add_one hM1 hM1Le
      let R1 : Mem 64 → Prop :=
        bytesMem s.aig0_ptr aig0Bs ⋆ array (t := i32) s.lnxt0 lnxt0 ⋆
        array (t := i32) s.out0 out0 ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆
        fd19ArenaCore s cxPtr cec2Bs piVal r1Latch R
      have hmLoop1 : (bytesMem s.aig1_ptr aig1Bs ⋆ array (t := i32) s.out1 out1 ⋆
          fdCtxMem cxPtr s ⋆ R1) m := by
        dsimp only [R1]; framecalc
      refine fd19_parse_outs_loop_wp Γ hPch hPnum cxPtr s.aig1_ptr s.aig1_len s.pos1 s.out1
        isImpl32 s.O1 (2#32 * s.M1 + 1#32) aig1Bs out1 s hdr1.M hdr1.O R1
        hAig1Len hB1 hO1 hM2p1.1 hOut1 Q X m hmLoop1 ?_
      intro ok s' out' m' hT hF hLen' hm'
      refine hQ ok s' out0 out' m' ?_ hF hOut0 hLen' ?_
      · intro hOk
        rcases hT hOk with ⟨arr, posEnd, hAux, hs', hOutEq⟩
        simp only [hGF, Bool.false_eq_true, ↓reduceIte]
        exact ⟨arr, posEnd, hAux, by simpa [hGF] using hs', hOutEq, trivial⟩
      · by_cases hOk : ok = true
        · rcases hT hOk with ⟨_, _, _, hs', _⟩
          simp only [hGF, Bool.false_eq_true, ↓reduceIte] at hs'
          rw [hs'] at hm' ⊢
          refine fd19Arena_pack (s := s) ?_ ?_
          · simp
          · dsimp only [R1] at hm'; framecalc
        · have hOkF : ok = false := Bool.eq_false_iff.mpr hOk
          rw [hF hOkF] at hm' ⊢
          refine fd19Arena_pack (s := s) ?_ ?_
          · simp
          · dsimp only [R1] at hm'; framecalc
  · intro J1 hJ1
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_eq_i32, wp_jnz]; constructor
    · intro hT
      have hTT : (isImpl32 == 0#32) = true := by simpa [Arg.val] using hT
      dsimp only [Arg.val]
      have hLd : loadVal m i64 cxPtr = some s.aig0_ptr := by
        simpa [FdCtxState.u64s] using load_fd_u64 0 (by decide) 0 rfl hmCtxReal
      apply wp_load_of hLd
      rw [wp_jump]; dsimp only [vals]; exact hJ1 _ _ ⟨rfl, by simp [hTT]⟩
    · intro hF
      have hFF : (isImpl32 == 0#32) = false := by simpa [Arg.val] using hF
      rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply wp_load_of (show loadVal m i64 (cxPtr + 24) = some s.aig1_ptr from
        load_fd_u64 3 (by decide) 24 rfl hmCtxReal)
      rw [wp_jump]; dsimp only [vals]; exact hJ1 _ _ ⟨rfl, by simp [hFF]⟩

/-! ## `fd19_parse_latches_wp` -/

private structure LatchesLoopSt where
  pCur : BitVec 64
  idx : BitVec 32
  bPrev : Bool
  nxtPrev : BitVec 32
  rstPrev : BitVec 32
  idxNat : Nat
  accNxt : Array UInt32
  accRst : Array LatchReset
  curLnxt : List (BitVec 32)

private theorem fd19_parse_one_latch_entry_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec)
    (bufPtr bufLen pCur pos1 pos1p1 : BitVec 64)
    (ibuf32 idx rstPrev nxt : BitVec 32) (aigBs : List UInt8)
    (Rentry : Mem 64 → Prop) (ml : Mem 64)
    (hdrI hdrM idxNat : Nat)
    (hBufLen : bufLen.toNat = aigBs.length)
    (hBufBound : bufPtr.toNat + bufLen.toNat < 2 ^ 64)
    (hPos1Lt : pos1.toNat < aigBs.length)
    (hPos1p1 : pos1p1.toNat = pos1.toNat + 1)
    (hI : ibuf32.toNat = hdrI) (hIdx : idx.toNat = idxNat)
    (hIdxBound : hdrI + 1 + idxNat < 2 ^ 31)
    (hParseNxt : parseDec aigBs pCur.toNat = some (⟨nxt⟩, pos1.toNat))
    (hNxtLe : ¬ (2 * hdrM + 1 < nxt.toNat))
    (hm : (bytesMem bufPtr aigBs ⋆ Rentry) ml)
    (J1 : Cont [i64, Ty.bool, i32])
    (Q : Post [Ty.bool]) (X : XPost)
    (hFail : wp Γ Q X (Expr.ret (Arg.imm false, ())) ml)
    (hJ1 : ∀ (posNext : BitVec 64) (bNext : Bool) (rstVal : BitVec 32) (r : LatchReset),
      parseOneLatch aigBs hdrI hdrM idxNat pCur.toNat = some (⟨nxt⟩, r, posNext.toNat) →
      J1 (posNext, bNext, rstVal, ()) ml) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 32, ()) }
        fun p_16 =>
        Expr.let_ { sig := [i8], code := OpCode.zext 8 32,
                    args := (Arg.var (BitVec.ofNat 8 aigBs[pos1.toNat].toNat), ()) } fun p_17 =>
          Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_16.fst, ()) }
            fun p_18 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by simp),
                        args := (Arg.var p_17.fst, Arg.var p_18.fst, ()) } fun p_19 =>
              Expr.jnz (Arg.var p_19.fst)
                (Expr.call "fd_pnum" (as := [i64, i64, i64])
                  (Arg.var bufPtr, Arg.var bufLen, Arg.var pos1p1, ())
                  fun (p : Tup Val [Ty.bool, i64, i32]) =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                 args := (Arg.imm 10, ()) } fun p_20 =>
                      Expr.call "fd_pch" (as := [i64, i64, i64, i8])
                        (Arg.var bufPtr, Arg.var bufLen, Arg.var p.snd.fst, Arg.var p_20.fst, ())
                        fun (p_21 : Tup Val [Ty.bool, i64]) =>
                        Expr.jnz (Arg.var p_21.fst)
                          (Expr.let_ { sig := [i32, i32],
                                       code := OpCode.cmp CmpOp.ne i32 Ty.bool (by simp),
                                       args := (Arg.var p.snd.snd.fst, Arg.imm 0, ()) } fun p_22 =>
                            Expr.jnz (Arg.var p_22.fst)
                              (Expr.let_ { sig := [i32, i32],
                                           code := OpCode.cmp CmpOp.ne i32 Ty.bool (by simp),
                                           args := (Arg.var p.snd.snd.fst, Arg.imm 1, ()) }
                                fun p_23 =>
                                Expr.jnz (Arg.var p_23.fst)
                                  (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                               args := (Arg.var ibuf32, Arg.imm 1, ()) }
                                    fun p_24 =>
                                    Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                                args := (Arg.var p_24.fst, Arg.var idx, ()) }
                                      fun p_25 =>
                                      Expr.let_ { sig := [i32, i32], code := OpCode.mul i32,
                                                  args := (Arg.imm 2, Arg.var p_25.fst, ()) }
                                        fun p_26 =>
                                        Expr.let_ { sig := [i32, i32],
                                                    code := OpCode.cmp CmpOp.ne i32 Ty.bool
                                                      (by simp),
                                                    args := (Arg.var p.snd.snd.fst,
                                                      Arg.var p_26.fst, ()) } fun p_27 =>
                                          Expr.jnz (Arg.var p_27.fst)
                                            (Expr.ret (Arg.imm false, ()))
                                            (Expr.jump J1 (Arg.var p_21.snd.fst,
                                              Arg.var p_21.fst, Arg.var p.snd.snd.fst, ())))
                                  (Expr.jump J1 (Arg.var p_21.snd.fst, Arg.var p_21.fst,
                                    Arg.var p.snd.snd.fst, ())))
                              (Expr.jump J1 (Arg.var p_21.snd.fst, Arg.var p_21.fst,
                                Arg.var p.snd.snd.fst, ())))
                          (Expr.ret (Arg.imm false, ())))
                    (Expr.ret (Arg.imm false, ())))
                (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 10, ()) }
                  fun p_20 =>
                  Expr.let_ { sig := [i8], code := OpCode.zext 8 32,
                              args := (Arg.var (BitVec.ofNat 8 aigBs[pos1.toNat].toNat), ()) }
                    fun p_21 =>
                    Expr.let_ { sig := [i8], code := OpCode.zext 8 32,
                                args := (Arg.var p_20.fst, ()) } fun p_22 =>
                      Expr.let_ { sig := [i32, i32],
                                  code := OpCode.cmp CmpOp.ne i32 Ty.bool (by simp),
                                  args := (Arg.var p_21.fst, Arg.var p_22.fst, ()) } fun p_23 =>
                        Expr.jnz (Arg.var p_23.fst)
                          (Expr.ret (Arg.imm false, ()))
                          (Expr.jump J1 (Arg.var pos1p1, Arg.imm true, Arg.var rstPrev, ()))))
      ml := by
  rw [wp_let_trunc_eq]; refine ⟨by decide, ?_⟩
  rw [wp_let_zext_eq]; refine ⟨by decide, ?_⟩
  rw [wp_let_zext_eq]; refine ⟨by decide, ?_⟩
  apply wp_let_cmp (hm := rfl); · rfl
  rw [liftCmp_eq_i32, wp_jnz]; constructor
  · intro hEq32Raw
    have hEq32 : aigBs[pos1.toNat] == 32 := by
      have h1 : (BitVec.setWidth 32 (BitVec.ofNat 8 aigBs[pos1.toNat].toNat) ==
          BitVec.setWidth 32 32#8) = true := by simpa [Arg.val] using hEq32Raw
      rwa [zext8_32_eq_iff, u8_beq_eq_bv] at h1
    have hNot10 : (aigBs[pos1.toNat] == 10) = false := by
      have hB : aigBs[pos1.toNat] = 32 := eq_of_beq hEq32
      rw [hB]; rfl
    apply wp_call_of_spec
    apply hPnum
    refine ⟨aigBs, Rentry, Nat.le_of_eq hBufLen, hBufBound, ?_, ?_⟩
    · dsimp only [Arg.val]; exact hm
    intro okRst pos2 rst hRstOk _
    rw [wp_jnz]; constructor
    · intro hOkRstTrue
      subst hOkRstTrue
      have hParseRst : parseDec aigBs (pos1.toNat + 1) = some (⟨rst⟩, pos2.toNat) := by
        have := hRstOk rfl
        dsimp only [Arg.val] at this
        rwa [hBufLen, List.take_length, hPos1p1] at this
      rw [wp_let_trunc_eq]; refine ⟨by decide, ?_⟩
      apply wp_call_of_spec
      apply hPch
      refine ⟨aigBs, Rentry, Nat.le_of_eq hBufLen, hBufBound, ?_, ?_⟩
      · dsimp only [Arg.val]; exact hm
      intro okNl pos3 hNlOk _
      rw [wp_jnz]; constructor
      · intro hOkNlTrue
        subst hOkNlTrue
        have hParseNl : parseCh aigBs pos2.toNat 10 = some pos3.toNat := by
          have := hNlOk rfl
          dsimp only [Arg.val] at this
          simpa [hBufLen, List.take_length] using this
        apply wp_let_cmp (hm := rfl); · rfl
        rw [liftCmp_ne_i32, wp_jnz]; constructor
        · intro hNe0
          have hRstNe0 : (⟨rst⟩ == (0 : UInt32)) = false := by
            have h1 : (!(rst == 0#32)) = true := by simpa [Arg.val] using hNe0
            have h2 : (rst == 0#32) = false := by simpa using h1
            simpa [UInt32.eq_iff_toBitVec_eq] using h2
          apply wp_let_cmp (hm := rfl); · rfl
          rw [liftCmp_ne_i32, wp_jnz]; constructor
          · intro hNe1
            have hRstNe1 : (⟨rst⟩ == (1 : UInt32)) = false := by
              have h1 : (!(rst == 1#32)) = true := by simpa [Arg.val] using hNe1
              have h2 : (rst == 1#32) = false := by simpa using h1
              simpa [UInt32.eq_iff_toBitVec_eq] using h2
            rw [wp_let_add_eq, lift2_add32]; dsimp only [Arg.val, Ty.hasFloat]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [wp_let_add_eq, lift2_add32]; dsimp only [Arg.val, Ty.hasFloat]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [wp_let_mul_eq, lift2_mul32]; dsimp only [Arg.val, Ty.hasFloat]
            simp only [Bool.false_eq_true, ↓reduceIte]
            apply wp_let_cmp (hm := rfl); · rfl
            rw [liftCmp_ne_i32, wp_jnz]; constructor
            · intro _
              exact hFail
            · intro hEqU
              have hRstEqBv : rst = 2#32 * (ibuf32 + 1#32 + idx) := by
                have h1 : (!(rst == 2#32 * (ibuf32 + 1#32 + idx))) = false := by
                  simpa [Arg.val] using hEqU
                have h2 : (rst == 2#32 * (ibuf32 + 1#32 + idx)) = true := by simpa using h1
                exact eq_of_beq h2
              have hRstEqNat : rst.toNat = 2 * (hdrI + 1 + idxNat) := by
                rw [hRstEqBv]
                exact bv32_two_mul_I_add_one_add_idx hI hIdx hIdxBound
              rw [wp_jump]; dsimp only [vals, Arg.val]
              apply hJ1 pos3 true rst LatchReset.undef
              simp [parseOneLatch, hParseNxt, hNxtLe, hPos1Lt,
                hNot10, hEq32, hParseRst, hParseNl, hRstNe0, hRstNe1, hRstEqNat]
          · intro hEq1
            have hRstEq1 : (⟨rst⟩ == (1 : UInt32)) = true := by
              have h1 : (!(rst == 1#32)) = false := by simpa [Arg.val] using hEq1
              have h2 : (rst == 1#32) = true := by simpa using h1
              simpa [UInt32.eq_iff_toBitVec_eq] using h2
            rw [wp_jump]; dsimp only [vals, Arg.val]
            apply hJ1 pos3 true rst LatchReset.one
            simp [parseOneLatch, hParseNxt, hNxtLe, hPos1Lt,
              hNot10, hEq32, hParseRst, hParseNl, hRstNe0, hRstEq1]
        · intro hEq0
          have hRstEq0 : (⟨rst⟩ == (0 : UInt32)) = true := by
            have h1 : (!(rst == 0#32)) = false := by simpa [Arg.val] using hEq0
            have h2 : (rst == 0#32) = true := by simpa using h1
            simpa [UInt32.eq_iff_toBitVec_eq] using h2
          rw [wp_jump]; dsimp only [vals, Arg.val]
          apply hJ1 pos3 true rst LatchReset.zero
          simp [parseOneLatch, hParseNxt, hNxtLe, hPos1Lt,
            hNot10, hEq32, hParseRst, hParseNl, hRstEq0]
      · intro _
        exact hFail
    · intro _
      exact hFail
  · intro _
    rw [wp_let_trunc_eq]; refine ⟨by decide, ?_⟩
    rw [wp_let_zext_eq]; refine ⟨by decide, ?_⟩
    rw [wp_let_zext_eq]; refine ⟨by decide, ?_⟩
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_ne_i32, wp_jnz]; constructor
    · intro _
      exact hFail
    · intro hEq10Raw
      have hEq10 : (aigBs[pos1.toNat] == 10) = true := by
        have h1 : (!(BitVec.setWidth 32 (BitVec.ofNat 8 aigBs[pos1.toNat].toNat) ==
            BitVec.setWidth 32 10#8)) = false := by simpa [Arg.val] using hEq10Raw
        have h2 : (BitVec.setWidth 32 (BitVec.ofNat 8 aigBs[pos1.toNat].toNat) ==
            BitVec.setWidth 32 10#8) = true := by simpa using h1
        rwa [zext8_32_eq_iff, u8_beq_eq_bv] at h2
      rw [wp_jump]; dsimp only [vals, Arg.val]
      apply hJ1 pos1p1 true rstPrev LatchReset.zero
      simp [parseOneLatch, hParseNxt, hNxtLe, hPos1Lt, hEq10, hPos1p1]

private def latchesLoopInner (cxPtr bufPtr bufLen arrPtr : BitVec 64)
    (isImpl32 ibuf32 lbuf32 m2p1 : BitVec 32)
    (Js : Tup Cont [[i64, i32, Ty.bool, i32, i32]]) :
    Tup Val [i64, i32, Ty.bool, i32, i32] → Expr Val Cont [Ty.bool] :=
  fun p_10 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by simp),
              args := (Arg.var p_10.snd.fst, Arg.var lbuf32, ()) } fun p_11 =>
  Expr.jnz (Arg.var p_11.fst)
    (Expr.call "fd_pnum" (as := [i64, i64, i64])
      (Arg.var bufPtr, Arg.var bufLen, Arg.var p_10.fst, ())
      fun (p : Tup Val [Ty.bool, i64, i32]) =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by simp),
                     args := (Arg.var p.snd.snd.fst, Arg.var m2p1, ()) } fun p_12 =>
          Expr.jnz (Arg.var p_12.fst)
            (Expr.ret (Arg.imm false, ()))
            (Expr.let_ { sig := [i64, i64],
                         code := OpCode.cmp CmpOp.uge i64 Ty.bool (by simp),
                         args := (Arg.var p.snd.fst, Arg.var bufLen, ()) } fun p_13 =>
              Expr.jnz (Arg.var p_13.fst)
                (Expr.ret (Arg.imm false, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var bufPtr, Arg.var p.snd.fst, ()) } fun p_14 =>
                  Expr.load i8 (Arg.var p_14.fst) fun ld =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p.snd.fst, Arg.imm 1, ()) } fun p_15 =>
                      Expr.group
                        (fun (_ : Tup Cont [[i64, Ty.bool, i32]]) =>
                          Blocks.cons (fun (p_16 : Tup Val [i64, Ty.bool, i32]) =>
                            Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                        args := (Arg.var p_10.snd.fst, ()) } fun p_17 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.var p_17.fst, Arg.imm 4, ()) } fun p_18 =>
                                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var arrPtr, Arg.var p_18.fst, ()) }
                                  fun p_19 =>
                                  Expr.store (Arg.var p.snd.snd.fst) (Arg.var p_19.fst)
                                    (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                                 args := (Arg.var p_10.snd.fst, Arg.imm 1, ()) }
                                      fun p_20 =>
                                      Expr.jump Js.fst (Arg.var p_16.fst, Arg.var p_20.fst,
                                        Arg.var p_16.snd.fst, Arg.var p.snd.snd.fst,
                                        Arg.var p_16.snd.snd.fst, ())))
                            Blocks.nil)
                        fun Js_1 =>
                        Expr.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                    args := (Arg.imm 32, ()) } fun p_16 =>
                          Expr.let_ { sig := [i8], code := OpCode.zext 8 32,
                                      args := (Arg.var ld, ()) } fun p_17 =>
                            Expr.let_ { sig := [i8], code := OpCode.zext 8 32,
                                        args := (Arg.var p_16.fst, ()) } fun p_18 =>
                              Expr.let_ { sig := [i32, i32],
                                          code := OpCode.cmp CmpOp.eq i32 Ty.bool (by simp),
                                          args := (Arg.var p_17.fst, Arg.var p_18.fst, ()) }
                                fun p_19 =>
                                Expr.jnz (Arg.var p_19.fst)
                                  (Expr.call "fd_pnum" (as := [i64, i64, i64])
                                    (Arg.var bufPtr, Arg.var bufLen, Arg.var p_15.fst, ())
                                    fun (p_r : Tup Val [Ty.bool, i64, i32]) =>
                                    Expr.jnz (Arg.var p_r.fst)
                                      (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                                   args := (Arg.imm 10, ()) } fun p_20 =>
                                        Expr.call "fd_pch" (as := [i64, i64, i64, i8])
                                          (Arg.var bufPtr, Arg.var bufLen,
                                            Arg.var p_r.snd.fst, Arg.var p_20.fst, ())
                                          fun (p_21 : Tup Val [Ty.bool, i64]) =>
                                          Expr.jnz (Arg.var p_21.fst)
                                            (Expr.let_ { sig := [i32, i32],
                                                         code := OpCode.cmp CmpOp.ne i32
                                                           Ty.bool (by simp),
                                                         args := (Arg.var p_r.snd.snd.fst,
                                                           Arg.imm 0, ()) } fun p_22 =>
                                              Expr.jnz (Arg.var p_22.fst)
                                                (Expr.let_ { sig := [i32, i32],
                                                             code := OpCode.cmp CmpOp.ne i32
                                                               Ty.bool (by simp),
                                                             args := (Arg.var p_r.snd.snd.fst,
                                                               Arg.imm 1, ()) } fun p_23 =>
                                                  Expr.jnz (Arg.var p_23.fst)
                                                    (Expr.let_ { sig := [i32, i32],
                                                                 code := OpCode.add i32,
                                                                 args := (Arg.var ibuf32,
                                                                   Arg.imm 1, ()) } fun p_24 =>
                                                      Expr.let_ { sig := [i32, i32],
                                                                  code := OpCode.add i32,
                                                                  args := (Arg.var p_24.fst,
                                                                    Arg.var p_10.snd.fst, ()) }
                                                        fun p_25 =>
                                                        Expr.let_ { sig := [i32, i32],
                                                                    code := OpCode.mul i32,
                                                                    args := (Arg.imm 2,
                                                                      Arg.var p_25.fst, ()) }
                                                          fun p_26 =>
                                                          Expr.let_
                                                            { sig := [i32, i32],
                                                              code := OpCode.cmp CmpOp.ne
                                                                i32 Ty.bool (by simp),
                                                              args := (Arg.var p_r.snd.snd.fst,
                                                                Arg.var p_26.fst, ()) }
                                                            fun p_27 =>
                                                            Expr.jnz (Arg.var p_27.fst)
                                                              (Expr.ret (Arg.imm false, ()))
                                                              (Expr.jump Js_1.fst
                                                                (Arg.var p_21.snd.fst,
                                                                  Arg.var p_21.fst,
                                                                  Arg.var p_r.snd.snd.fst, ())))
                                                    (Expr.jump Js_1.fst (Arg.var p_21.snd.fst,
                                                      Arg.var p_21.fst, Arg.var p_r.snd.snd.fst,
                                                      ())))
                                                (Expr.jump Js_1.fst (Arg.var p_21.snd.fst,
                                                  Arg.var p_21.fst, Arg.var p_r.snd.snd.fst, ())))
                                            (Expr.ret (Arg.imm false, ())))
                                      (Expr.ret (Arg.imm false, ())))
                                  (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                               args := (Arg.imm 10, ()) } fun p_20 =>
                                    Expr.let_ { sig := [i8], code := OpCode.zext 8 32,
                                                args := (Arg.var ld, ()) } fun p_21 =>
                                      Expr.let_ { sig := [i8], code := OpCode.zext 8 32,
                                                  args := (Arg.var p_20.fst, ()) } fun p_22 =>
                                        Expr.let_ { sig := [i32, i32],
                                                    code := OpCode.cmp CmpOp.ne i32 Ty.bool
                                                      (by simp),
                                                    args := (Arg.var p_21.fst, Arg.var p_22.fst,
                                                      ()) } fun p_23 =>
                                          Expr.jnz (Arg.var p_23.fst)
                                            (Expr.ret (Arg.imm false, ()))
                                            (Expr.jump Js_1.fst (Arg.var p_15.fst, Arg.var p.fst,
                                              Arg.var p_10.snd.snd.snd.snd.fst, ()))))))
        (Expr.ret (Arg.imm false, ())))
    (Expr.group
      (fun (_ : Tup Cont [[]]) =>
        Blocks.cons (fun _ => Expr.ret (Arg.imm true, ())) Blocks.nil)
      fun Js =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by simp),
                  args := (Arg.var isImpl32, Arg.imm 0, ()) } fun p_12 =>
        Expr.jnz (Arg.var p_12.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var cxPtr, Arg.imm 16, ()) } fun p =>
            Expr.store (Arg.var p_10.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var cxPtr, Arg.imm 40, ()) } fun p =>
            Expr.store (Arg.var p_10.fst) (Arg.var p.fst) (Expr.jump Js.fst ())))

private theorem fd19_parse_latches_loop_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec)
    (cxPtr bufPtr bufLen initPos arrPtr : BitVec 64)
    (isImpl32 ibuf32 lbuf32 m2p1 : BitVec 32)
    (aigBs : List UInt8) (initLnxt : List (BitVec 32)) (s : FdCtxState)
    (hdrI hdrL hdrM : Nat) (Rloop : Mem 64 → Prop)
    (hBufLen : bufLen.toNat = aigBs.length)
    (hBufBound : bufPtr.toNat + bufLen.toNat < 2 ^ 64)
    (hI : ibuf32.toNat = hdrI) (hL : lbuf32.toNat = hdrL)
    (hM2p1 : m2p1.toNat = 2 * hdrM + 1)
    (hILBound : hdrI + hdrL < 2 ^ 31)
    (hInitLen : initLnxt.length = hdrL)
    (Q : Post [Ty.bool]) (X : XPost) (m0 : Mem 64)
    (hm0 : (bytesMem bufPtr aigBs ⋆ array (t := i32) arrPtr initLnxt ⋆ fdCtxMem cxPtr s ⋆ Rloop) m0)
    (hPost : ∀ (ok : Bool) (s' : FdCtxState) (lnxt' : List (BitVec 32)) (m' : Mem 64),
      (ok = true → ∃ arr lrst posEnd,
        parseLatchesAux aigBs hdrI hdrM hdrL 0 initPos.toNat #[] #[] = some (arr, lrst, posEnd) ∧
        s' = (if (isImpl32 == 0#32) = true
              then { s with pos0 := BitVec.ofNat 64 posEnd }
              else { s with pos1 := BitVec.ofNat 64 posEnd }) ∧
        lnxt' = List.map UInt32.toBitVec arr.toList) →
      (ok = false → s' = s) →
      lnxt'.length = hdrL →
      (bytesMem bufPtr aigBs ⋆ array (t := i32) arrPtr lnxt' ⋆ fdCtxMem cxPtr s' ⋆ Rloop) m' →
      Q (ok, ()) m') :
    wp Γ Q X
      (Expr.group
        (fun (Js : Tup Cont [[i64, i32, Ty.bool, i32, i32]]) =>
          Blocks.cons
            (latchesLoopInner cxPtr bufPtr bufLen arrPtr isImpl32 ibuf32 lbuf32 m2p1 Js)
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var initPos, Arg.imm 0, Arg.imm false,
          Arg.imm 0, Arg.imm 0, ()))
      m0 := by
  let proj : LatchesLoopSt → Tup Val [i64, i32, Ty.bool, i32, i32] :=
    fun st => (st.pCur, st.idx, st.bPrev, st.nxtPrev, st.rstPrev, ())
  let μ : LatchesLoopSt → Nat := fun st => hdrL - st.idxNat
  let Inv : LatchesLoopSt → Mem 64 → Prop := fun st ml =>
    st.idx.toNat = st.idxNat ∧
    st.idxNat ≤ hdrL ∧
    st.accNxt.size = st.idxNat ∧
    st.accRst.size = st.idxNat ∧
    st.curLnxt.length = hdrL ∧
    (∀ k, k < st.idxNat → st.curLnxt.getD k 0#32 = (st.accNxt.getD k 0).toBitVec) ∧
    parseLatchesAux aigBs hdrI hdrM hdrL 0 initPos.toNat #[] #[] =
      parseLatchesAux aigBs hdrI hdrM hdrL st.idxNat st.pCur.toNat st.accNxt st.accRst ∧
    (bytesMem bufPtr aigBs ⋆ array (t := i32) arrPtr st.curLnxt ⋆ fdCtxMem cxPtr s ⋆ Rloop) ml
  apply wp_while_record_mem proj μ Inv
  · intro J hJ
    rw [wp_jump]
    apply hJ ⟨initPos, 0#32, false, 0#32, 0#32, 0, #[], #[], initLnxt⟩
    refine ⟨by simp, Nat.zero_le _, by simp, by simp, hInitLen,
      fun _ hk => absurd hk (Nat.not_lt_zero _), rfl, hm0⟩
  · intro J st ml hInv hRec
    rcases hInv with ⟨hIdxEq, hIdxLe, hAccNxtSz, hAccRstSz, hCurLen, hPref, hEqParse, hml⟩
    simp only [Blocks.get, latchesLoopInner]
    dsimp only [proj]
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_ult_i32, wp_jnz]; constructor
    · intro hUlt
      have hUltNat : st.idxNat < hdrL := by
        dsimp only [Arg.val] at hUlt
        have hB : st.idx < lbuf32 := of_decide_eq_true hUlt
        have := BitVec.lt_def.mp hB
        simpa [hIdxEq, hL] using this
      apply wp_call_of_spec
      apply hPnum
      refine ⟨aigBs, (array (t := i32) arrPtr st.curLnxt ⋆ fdCtxMem cxPtr s ⋆ Rloop),
        Nat.le_of_eq hBufLen, hBufBound, ?_, ?_⟩
      · dsimp only [Arg.val]; framecalc
      intro okNum pos1 nxt hNumOk _
      rw [wp_jnz]; constructor
      · intro hOkNumTrue
        subst hOkNumTrue
        have hParseDec : parseDec aigBs st.pCur.toNat = some (⟨nxt⟩, pos1.toNat) := by
          have := hNumOk rfl
          dsimp only [Arg.val] at this
          rwa [hBufLen, List.take_length] at this
        apply wp_let_cmp (hm := rfl); · rfl
        rw [liftCmp_ugt_i32, wp_jnz]; constructor
        · intro _
          rw [wp_ret]
          exact hPost false s st.curLnxt ml (fun h => by cases h) (fun _ => rfl) hCurLen hml
        · intro hNotUgt
          have hNxtLe : ¬ (2 * hdrM + 1 < nxt.toNat) := by
            dsimp only [Arg.val] at hNotUgt
            have hLe : nxt ≤ m2p1 := BitVec.not_lt.mp (of_decide_eq_false hNotUgt)
            have := BitVec.le_def.mp hLe
            omega
          apply wp_let_cmp (hm := rfl); · rfl
          rw [liftCmp_uge_i64, wp_jnz]; constructor
          · intro _
            rw [wp_ret]
            exact hPost false s st.curLnxt ml (fun h => by cases h) (fun _ => rfl) hCurLen hml
          · intro hNotUge
            have hPos1Lt : pos1.toNat < aigBs.length := by
              dsimp only [Arg.val] at hNotUge
              have hLt : pos1 < bufLen := BitVec.not_le.mp (of_decide_eq_false hNotUge)
              have := BitVec.lt_def.mp hLt
              omega
            rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hLd : loadVal ml i8 (bufPtr + pos1) =
                some (BitVec.ofNat 8 aigBs[pos1.toNat].toNat) := by
              have hmlB : (bytesMem bufPtr aigBs ⋆
                  (array (t := i32) arrPtr st.curLnxt ⋆ fdCtxMem cxPtr s ⋆ Rloop)) ml := by
                framecalc
              have h1 := load_bytesMem_at hPos1Lt (by omega) hmlB
              simpa [BitVec.ofNat_toNat] using h1
            apply wp_load_of hLd
            rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hPos1p1 : (pos1 + 1#64).toNat = pos1.toNat + 1 := by
              have hlt : pos1.toNat + 1 < 2 ^ 64 := by omega
              simp [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
            apply wp_join1 (ts := [i64, Ty.bool, i32]) (P := fun res ml' => ml' = ml ∧
              ∃ (r : LatchReset) (posNext : BitVec 64),
                res.fst = posNext ∧
                parseOneLatch aigBs hdrI hdrM st.idxNat st.pCur.toNat =
                  some (⟨nxt⟩, r, posNext.toNat))
            · intro _ ⟨posNext, bNext, rstVal, _⟩ ml' ⟨_, r, posN, hFst, hLatch⟩
              subst ml'
              dsimp only at hFst
              subst hFst
              simp only [Blocks.get]
              rw [wp_let_zext_eq]; refine ⟨by decide, ?_⟩
              rw [wp_let_mul_eq, lift2_mul64]; dsimp only [Arg.val, Ty.hasFloat]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hmlArr : (array (t := i32) arrPtr st.curLnxt ⋆
                  (bytesMem bufPtr aigBs ⋆ fdCtxMem cxPtr s ⋆ Rloop)) ml := by
                framecalc
              have hStIdxLt : st.idx.toNat < st.curLnxt.length := by omega
              have hStore := c0_store_array32_u32 nxt hmlArr hStIdxLt
              refine ⟨hStore.1, ?_⟩
              have hm1 : (bytesMem bufPtr aigBs ⋆
                  array (t := i32) arrPtr (st.curLnxt.set st.idxNat nxt) ⋆
                  fdCtxMem cxPtr s ⋆ Rloop)
                  (storeMem ml i32 (arrPtr + BitVec.setWidth 64 st.idx * 4#64) nxt) := by
                have hS2 := hStore.2
                rw [hIdxEq] at hS2
                framecalc
              rw [wp_let_add_eq, lift2_add32]; dsimp only [Arg.val, Ty.hasFloat]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [wp_jump]; dsimp only [vals, Arg.val]
              have hIdxNextNat : (st.idx + 1#32).toNat = st.idxNat + 1 := by
                have hlt : st.idxNat + 1 < 2 ^ 32 := by omega
                simp [BitVec.toNat_add, hIdxEq, Nat.mod_eq_of_lt hlt]
              have hEqParse' : parseLatchesAux aigBs hdrI hdrM hdrL 0 initPos.toNat #[] #[] =
                  parseLatchesAux aigBs hdrI hdrM hdrL (st.idxNat + 1) posNext.toNat
                    (st.accNxt.push ⟨nxt⟩) (st.accRst.push r) := by
                rw [hEqParse, parseLatchesAux_one_step hUltNat, hLatch]
              apply hRec ⟨posNext, st.idx + 1#32, bNext, nxt, rstVal, st.idxNat + 1,
                  st.accNxt.push ⟨nxt⟩, st.accRst.push r, st.curLnxt.set st.idxNat nxt⟩ _
                (by dsimp [μ]; omega)
              refine ⟨hIdxNextNat, hUltNat, by simp [hAccNxtSz], by simp [hAccRstSz],
                by simp [hCurLen], latch_prefix_push (hCurLen ▸ hUltNat) hAccNxtSz hPref,
                hEqParse', hm1⟩
            · intro J1 hJ1
              refine fd19_parse_one_latch_entry_wp Γ hPch hPnum bufPtr bufLen st.pCur pos1
                (pos1 + 1#64) ibuf32 st.idx st.rstPrev nxt aigBs
                (array (t := i32) arrPtr st.curLnxt ⋆ fdCtxMem cxPtr s ⋆ Rloop) ml
                hdrI hdrM st.idxNat hBufLen hBufBound hPos1Lt hPos1p1 hI hIdxEq
                (by omega) hParseDec hNxtLe (by framecalc) J1 Q X ?_ ?_
              · rw [wp_ret]
                exact hPost false s st.curLnxt ml (fun h => by cases h) (fun _ => rfl) hCurLen hml
              · intro posNext bNext rstVal r hLatch
                exact hJ1 _ _ ⟨rfl, r, posNext, rfl, hLatch⟩
      · intro _
        rw [wp_ret]
        exact hPost false s st.curLnxt ml (fun h => by cases h) (fun _ => rfl) hCurLen hml
    · intro hNotUlt
      have hIdxEqL : st.idxNat = hdrL := by
        dsimp only [Arg.val] at hNotUlt
        have hGe : lbuf32 ≤ st.idx := BitVec.not_lt.mp (of_decide_eq_false hNotUlt)
        have hGeNat := BitVec.le_def.mp hGe
        omega
      apply wp_join1 (ts := []) (P := fun _ mf =>
        ∃ s',
          s' = (if (isImpl32 == 0#32) = true
                then { s with pos0 := st.pCur }
                else { s with pos1 := st.pCur }) ∧
          (bytesMem bufPtr aigBs ⋆ array (t := i32) arrPtr st.curLnxt ⋆
            fdCtxMem cxPtr s' ⋆ Rloop) mf)
      · intro _ _ mf ⟨s', hs', hmf⟩
        simp only [Blocks.get]
        rw [wp_ret]
        apply hPost true s' st.curLnxt mf
        · intro _
          have hAuxEnd : parseLatchesAux aigBs hdrI hdrM hdrL 0 initPos.toNat #[] #[] =
              some (st.accNxt, st.accRst, st.pCur.toNat) := by
            rw [hEqParse, parseLatchesAux_step]
            simp [hIdxEqL]
          refine ⟨st.accNxt, st.accRst, st.pCur.toNat, hAuxEnd, ?_, ?_⟩
          · simp [hs', BitVec.ofNat_toNat]
          · exact list_eq_map_toBitVec_of_prefix hCurLen (by simp [hAccNxtSz, hIdxEqL])
              (fun k hk => hPref k (by omega))
        · intro hFalse; cases hFalse
        · exact hCurLen
        · exact hmf
      · intro Jexit hJexit
        apply wp_let_cmp (hm := rfl); · rfl
        rw [liftCmp_eq_i32, wp_jnz]; constructor
        · intro hG
          have hGT : (isImpl32 == 0#32) = true := by simpa [Arg.val] using hG
          rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hmlCtx : (fdCtxMem cxPtr s ⋆
              (bytesMem bufPtr aigBs ⋆ array (t := i32) arrPtr st.curLnxt ⋆ Rloop)) ml := by
            framecalc
          have hStore := store_fd_u64 2 (by decide) 16 rfl hmlCtx
            st.pCur { s with pos0 := st.pCur } rfl rfl
          refine ⟨hStore.1, ?_⟩
          rw [wp_jump]; dsimp only [vals, Arg.val]
          refine hJexit () _ ⟨{ s with pos0 := st.pCur }, by simp [hGT], ?_⟩
          have hS2 := hStore.2
          framecalc
        · intro hNotG
          have hGF : (isImpl32 == 0#32) = false := by simpa [Arg.val] using hNotG
          rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hmlCtx : (fdCtxMem cxPtr s ⋆
              (bytesMem bufPtr aigBs ⋆ array (t := i32) arrPtr st.curLnxt ⋆ Rloop)) ml := by
            framecalc
          have hStore := store_fd_u64 5 (by decide) 40 rfl hmlCtx
            st.pCur { s with pos1 := st.pCur } rfl rfl
          refine ⟨hStore.1, ?_⟩
          rw [wp_jump]; dsimp only [vals, Arg.val]
          refine hJexit () _ ⟨{ s with pos1 := st.pCur }, by simp [hGF], ?_⟩
          have hS2 := hStore.2
          framecalc

theorem fd19_parse_latches_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fd19ParseLatchesSpec xs m Q X → Func.wp Γ fd_parse_latches_body xs m Q X := by
  intro ⟨cxPtr, isImpl32, ()⟩ m Q X hSpec
  rcases hSpec with ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1,
    hdr0, hdr1, rm, R, hInit, hm, hQ⟩
  rcases fd19_hdr_bounds_of_initOk hInit with ⟨hM0Le, hM1Le, _hM0Eq, _hM1Eq, _hO0Lt, _hO1Lt,
    hAig0Len, hAig1Len, hB0, hB1,
    hM0, hI0, hL0, _hO0, hM1, hI1, hL1, _hO1, hLn0, _hOut0, hLn1, _hOut1⟩
  have hmCtxReal := fd19Arena_unpack hm
  unfold Func.wp fd_parse_latches_body
  apply wp_join1 (ts := [i64]) (P := fun res ml => ml = m ∧ res =
    (if (isImpl32 == 0#32) = true then s.aig0_ptr else s.aig1_ptr, ()))
  · intro _ ⟨bufPtr, _⟩ ml ⟨_, hv⟩; subst ml
    simp only [Blocks.get]
    have hBufEq := Prod.mk.inj hv |>.1; subst hBufEq
    refine wp_join_fd i64 (load_fd_u64 1 (by decide) 8 rfl hmCtxReal)
      (load_fd_u64 4 (by decide) 32 rfl hmCtxReal) ?_
    intro bufLen hLenEq; subst hLenEq
    refine wp_join_fd i64 (load_fd_u64 2 (by decide) 16 rfl hmCtxReal)
      (load_fd_u64 5 (by decide) 40 rfl hmCtxReal) ?_
    intro initPos hPosEq; subst hPosEq
    refine wp_join_fd i32 (load_fd_u32 1 (by decide) 140 rfl hmCtxReal)
      (load_fd_u32 6 (by decide) 160 rfl hmCtxReal) ?_
    intro ibuf32 hIEq; subst hIEq
    refine wp_join_fd i32 (load_fd_u32 2 (by decide) 144 rfl hmCtxReal)
      (load_fd_u32 7 (by decide) 164 rfl hmCtxReal) ?_
    intro lbuf32 hLEq; subst hLEq
    refine wp_join_fd i32 (load_fd_u32 0 (by decide) 136 rfl hmCtxReal)
      (load_fd_u32 5 (by decide) 156 rfl hmCtxReal) ?_
    intro mbuf32 hMEq; subst hMEq
    rw [wp_let_mul_eq, lift2_mul32]; dsimp only [Arg.val, Ty.hasFloat]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [wp_let_add_eq, lift2_add32]; dsimp only [Arg.val, Ty.hasFloat]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine wp_join_fd i64 (load_fd_u64 13 (by decide) 104 rfl hmCtxReal)
      (load_fd_u64 15 (by decide) 120 rfl hmCtxReal) ?_
    intro arrPtr hArrEq; subst hArrEq
    change wp Γ Q X
      (Expr.group
        (fun Js =>
          Blocks.cons
            (latchesLoopInner cxPtr _ _ _ isImpl32 _ _ _ Js)
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var _, Arg.imm 0, Arg.imm false,
          Arg.imm 0, Arg.imm 0, ()))
      m
    by_cases hG : (isImpl32 == 0#32) = true
    · simp only [hG, ↓reduceIte]
      have hM2p1 := bv32_two_mul_add_one hM0 hM0Le
      have hIL0 : hdr0.I + hdr0.L < 2 ^ 31 := by unfold aigerMaxM at hM0Le; omega
      let R0 : Mem 64 → Prop :=
        bytesMem s.aig1_ptr aig1Bs ⋆ array (t := i32) s.out0 out0 ⋆
        array (t := i32) s.lnxt1 lnxt1 ⋆ array (t := i32) s.out1 out1 ⋆
        fd19ArenaCore s cxPtr cec2Bs piVal r1Latch R
      have hmLoop0 : (bytesMem s.aig0_ptr aig0Bs ⋆ array (t := i32) s.lnxt0 lnxt0 ⋆
          fdCtxMem cxPtr s ⋆ R0) m := by
        dsimp only [R0]; framecalc
      refine fd19_parse_latches_loop_wp Γ hPch hPnum cxPtr s.aig0_ptr s.aig0_len
        s.pos0 s.lnxt0 isImpl32 s.I0 s.L0 (2#32 * s.M0 + 1#32) aig0Bs lnxt0 s
        hdr0.I hdr0.L hdr0.M R0 hAig0Len hB0 hI0 hL0 hM2p1.1 hIL0 hLn0
        Q X m hmLoop0 ?_
      intro ok s' lnxt' m' hT hF hLen' hm'
      refine hQ ok s' lnxt' lnxt1 m' ?_ hF hLen' hLn1 ?_
      · intro hOk
        rcases hT hOk with ⟨arr, lrst, posEnd, hAux, hs', hLnEq⟩
        simp only [hG, ↓reduceIte]
        exact ⟨arr, lrst, posEnd, hAux, by simpa [hG] using hs', hLnEq, trivial⟩
      · by_cases hOk : ok = true
        · rcases hT hOk with ⟨_, _, _, _, hs', _⟩
          simp only [hG, ↓reduceIte] at hs'
          rw [hs'] at hm' ⊢
          refine fd19Arena_pack (s := s) ?_ ?_
          · simp
          · dsimp only [R0] at hm'; framecalc
        · have hOkF : ok = false := Bool.eq_false_iff.mpr hOk
          rw [hF hOkF] at hm' ⊢
          refine fd19Arena_pack (s := s) ?_ ?_
          · simp
          · dsimp only [R0] at hm'; framecalc
    · have hGF : (isImpl32 == 0#32) = false := Bool.eq_false_iff.mpr hG
      simp only [hGF, Bool.false_eq_true, ↓reduceIte]
      have hM2p1 := bv32_two_mul_add_one hM1 hM1Le
      have hIL1 : hdr1.I + hdr1.L < 2 ^ 31 := by unfold aigerMaxM at hM1Le; omega
      let R1 : Mem 64 → Prop :=
        bytesMem s.aig0_ptr aig0Bs ⋆ array (t := i32) s.lnxt0 lnxt0 ⋆
        array (t := i32) s.out0 out0 ⋆ array (t := i32) s.out1 out1 ⋆
        fd19ArenaCore s cxPtr cec2Bs piVal r1Latch R
      have hmLoop1 : (bytesMem s.aig1_ptr aig1Bs ⋆ array (t := i32) s.lnxt1 lnxt1 ⋆
          fdCtxMem cxPtr s ⋆ R1) m := by
        dsimp only [R1]; framecalc
      refine fd19_parse_latches_loop_wp Γ hPch hPnum cxPtr s.aig1_ptr s.aig1_len
        s.pos1 s.lnxt1 isImpl32 s.I1 s.L1 (2#32 * s.M1 + 1#32) aig1Bs lnxt1 s
        hdr1.I hdr1.L hdr1.M R1 hAig1Len hB1 hI1 hL1 hM2p1.1 hIL1 hLn1
        Q X m hmLoop1 ?_
      intro ok s' lnxt' m' hT hF hLen' hm'
      refine hQ ok s' lnxt0 lnxt' m' ?_ hF hLn0 hLen' ?_
      · intro hOk
        rcases hT hOk with ⟨arr, lrst, posEnd, hAux, hs', hLnEq⟩
        simp only [hGF, Bool.false_eq_true, ↓reduceIte]
        exact ⟨arr, lrst, posEnd, hAux, by simpa [hGF] using hs', hLnEq, trivial⟩
      · by_cases hOk : ok = true
        · rcases hT hOk with ⟨_, _, _, _, hs', _⟩
          simp only [hGF, Bool.false_eq_true, ↓reduceIte] at hs'
          rw [hs'] at hm' ⊢
          refine fd19Arena_pack (s := s) ?_ ?_
          · simp
          · dsimp only [R1] at hm'; framecalc
        · have hOkF : ok = false := Bool.eq_false_iff.mpr hOk
          rw [hF hOkF] at hm' ⊢
          refine fd19Arena_pack (s := s) ?_ ?_
          · simp
          · dsimp only [R1] at hm'; framecalc
  · intro J1 hJ1
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_eq_i32, wp_jnz]; constructor
    · intro hT
      have hTT : (isImpl32 == 0#32) = true := by simpa [Arg.val] using hT
      dsimp only [Arg.val]
      have hLd : loadVal m i64 cxPtr = some s.aig0_ptr := by
        simpa [FdCtxState.u64s] using load_fd_u64 0 (by decide) 0 rfl hmCtxReal
      apply wp_load_of hLd
      rw [wp_jump]; dsimp only [vals]; exact hJ1 _ _ ⟨rfl, by simp [hTT]⟩
    · intro hF
      have hFF : (isImpl32 == 0#32) = false := by simpa [Arg.val] using hF
      rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply wp_load_of (show loadVal m i64 (cxPtr + 24) = some s.aig1_ptr from
        load_fd_u64 3 (by decide) 24 rfl hmCtxReal)
      rw [wp_jump]; dsimp only [vals]; exact hJ1 _ _ ⟨rfl, by simp [hFF]⟩

end LeanQbe.T.Examples.Cec.FrontDoor19.Proofs
