module

import LeanQbe.T.Logic.FrameCalc.Std
meta import LeanQbe.T.Logic.FrameCalc.Std

/-!
# framecalc v2: the `Addr` module (spike S3 cases through framecalc)

Addresses are decided by the kernel's solver check, where Grind's `[grind hom]` rules translate
`BitVec 64` equations for CutSat. `Addr` adds two hom rules (scoped to `LeanQbe.T.FC`).
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

namespace FCAddrTest

opaque pt : BitVec 64 → Nat → Mem 64 → Prop

-- ring normalisation (shipped)
theorem addr_const (m : Mem 64) (a : BitVec 64) (h : pt (a + 8 + 8) 0 m) : pt (a + 16) 0 m := by
  framecalc
theorem addr_shift (m : Mem 64) (a j : BitVec 64) (h : pt (a + 4 * j) 0 m) :
    pt (a + (j <<< 2)) 0 m := by framecalc
theorem addr_neg (m : Mem 64) (hdr : BitVec 64) (h : pt (hdr - 2304 + 8) 0 m) :
    pt (hdr - 2296) 0 m := by framecalc

-- symbolic `ofNat` offsets (needs `BitVec.toNat_ofNat`)
theorem addr_ofNat (m : Mem 64) (a : BitVec 64) (off len : Nat)
    (h : pt (a + BitVec.ofNat 64 (off + len)) 0 m) :
    pt (a + BitVec.ofNat 64 off + BitVec.ofNat 64 len) 0 m := by
  framecalc
theorem addr_ofNat_hyp (m : Mem 64) (a : BitVec 64) (i j : Nat) (hij : i + 1 = j)
    (h : pt (a + BitVec.ofNat 64 (8 * j)) 0 m) : pt (a + BitVec.ofNat 64 (8 * i) + 8) 0 m := by
  framecalc

-- X64 SIB (needs `BitVec.toInt_eq_toNat_bmod`)
theorem addr_sib (m : Mem 64) (base idx : BitVec 64)
    (h : pt (BitVec.ofInt 64 (base.toInt + idx.toInt * 8 + 16)) 0 m) :
    pt (base + idx * 8 + 16) 0 m := by
  framecalc

-- AArch64 UXTW
theorem addr_uxtw (m : Mem 64) (a : BitVec 64) (w : BitVec 32)
    (h : pt (a + (w.zeroExtend 64 <<< 3)) 0 m) : pt (a + 8 * w.setWidth 64) 0 m := by
  framecalc

-- record field and alias hypothesis
structure Rec where
  p : BitVec 64
  q : BitVec 64

theorem addr_record (m : Mem 64) (a b : BitVec 64) (s : Rec) (hs : s = ⟨a, b⟩) (hb : b = a + 8)
    (h : pt (s.p + 16) 0 m) : pt (b + 8) 0 m := by
  framecalc

-- `Nat.cast` literal (`((33608 : Nat) : BitVec 64)`) matches `#64` spelling
theorem addr_nat_cast (m : Mem 64) (p i : BitVec 64)
    (h : pt (p + ((33608 : Nat) : BitVec 64) + (i <<< 3)) 0 m) :
    pt (p + 33608#64 + (i <<< 3)) 0 m := by
  framecalc

-- `Nat.cast` literal in `FC.Addr.offset?` against `#64` spelling
theorem addr_nat_cast_bytes (m : Mem 64) (p : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop)
    (hlen : bs.length = 16)
    (h : (bytes (p + 33608#64) bs ⋆ R) m) :
    ∃ (sub : List UInt8) (F : Mem 64 → Prop),
      (bytes (p + ((33608 : Nat) : BitVec 64) + 8) sub ⋆ F) m ∧ sub.length = 4 := by
  framecalc

-- distinct negative offsets from the same base fail fast without a solver query
/-- distinct offsets from the same base -/
#guard_msgs (substring := true) in
example (m : Mem 64) (hdr : BitVec 64) (h : pt (hdr - 2304) 0 m) : pt (hdr - 2296) 0 m := by
  framecalc

#eval Lean.collectAxioms ``addr_const
#eval Lean.collectAxioms ``addr_ofNat
#eval Lean.collectAxioms ``addr_sib
#eval Lean.collectAxioms ``addr_record
#eval Lean.collectAxioms ``addr_nat_cast
#eval Lean.collectAxioms ``addr_nat_cast_bytes

end FCAddrTest
