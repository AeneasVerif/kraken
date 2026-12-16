/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Canonical Specifications for BoringSSL `BIO_s_mem` (`Spec.Crypto.Bio.BioMem`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof.*`/`Src.Crypto.*`
imports) for all `11` C++0 functions in `Src/Crypto/Bio/BioMem.lean` (upstream
`crypto/bio/bio_mem.cc`):
- `bsslBioMemCreateSpec` (`bssl_bio_mem_create`): `region b 40` + null rejection
- `bsslBioMemDestroySpec` (`bssl_bio_mem_destroy`): clears `rd`/`wr`/`flags`/`eof`, preserves `buf`
- `bsslBioMemInitSpec` (`bssl_bio_mem_init`): `region bioPtr 40`, no unused `buf.At` requirement
- `bsslBioMemBwriteSpec` (`bssl_bio_mem_bwrite`): null/`l < 0`/`bio.buf == 0`/full + RAM/`.rodata`
- `bsslBioMemBreadSpec` (`bssl_bio_mem_bread`): null/`l < 0`/`bio.buf == 0`/`wr < rd`/EOF + `region`
- `bsslBioMemBwriteExSpec` (`bssl_bio_mem_bwrite_ex`): `region wrPtr 8` + delegates to `bwrite`
- `bsslBioMemBputsSpec` (`bssl_bio_mem_bputs`): bounded 64 KiB `strlen` (RAM/`.rodata`) + `bwrite`
- `bsslBioMemBgetsSpec` (`bssl_bio_mem_bgets`): line-buffered NUL-terminated read (`'\n'` stop)
- `bsslBioMemCtrlSpec` (`bssl_bio_mem_ctrl`): all 5 control commands + `b == 0` + `wr < rd`
- `bsslBioMemCallbackCtrlSpec` (`bssl_bio_mem_callback_ctrl`): pure `0#64` return
- `bsslBioSMemSpec` (`bssl_bio_s_mem`): `.data.rel.ro` `k_bio_mem_method` getter
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Pure Helpers -/

/-- Read-only byte slice readable from frame `R` (disjoint from mutated BIO state) or disjoint
`.rodata` `ro.mem`. -/
def BioFrameBytesReadable (ro : RoState) (m : Mem 64) (R : Mem 64 → Prop)
    (p : BitVec 64) (bs : List UInt8) : Prop :=
  (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
  (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-- Take prefix of `xs` up to and including the first occurrence of `stop` (e.g. `'\n' = 10`). -/
def takeUpToInclusive (xs : List UInt8) (stop : UInt8) : List UInt8 :=
  match xs with
  | [] => []
  | x :: rest => if x == stop then [x] else x :: takeUpToInclusive rest stop

/-! ## 2. Canonical `BIO_MEM` Function Specifications (`11` functions) -/

/-- Specification of `bssl_bio_mem_create(b)` (`bio_mem.cc:mem_new`):
returns `0#32` on `b = 0#64`; otherwise initializes `region b 40` to `{ 0, 0, 0, 0, 1, 0 }` and
returns `1#32`. -/
def bsslBioMemCreateSpec : Spec [i64] [i32] :=
  fun (b, ()) m Q _ =>
    if b = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (R : Mem 64 → Prop),
        (region b 40 ⋆ R) m ∧
        ∀ m',
          (Eq ((BSSL_BIO_MEM.mk 0#64 0#64 0#64 0#64 1#32 0#32).At b) ⋆ R) m' →
          Q (1#32, ()) m'

/-- Specification of `bssl_bio_mem_destroy(b)` (`bio_mem.cc:mem_free`):
returns `1#32` on `b = 0#64` (`m` untouched); otherwise clears `rd`, `wr`, `flags`, `eof` while
preserving `buf` and `cap`, returning `1#32`. -/
def bsslBioMemDestroySpec : Spec [i64] [i32] :=
  fun (b, ()) m Q _ =>
    if b = 0#64 then
      Q (1#32, ()) m
    else
      ∃ (bio : BSSL_BIO_MEM) (R : Mem 64 → Prop),
        (Eq (bio.At b) ⋆ R) m ∧
        ∀ m',
          (Eq (({ bio with rd := 0#64, wr := 0#64, flags := 0#32, eof := 0#32 }).At b) ⋆ R) m' →
          Q (1#32, ()) m'

/-- Specification of `bssl_bio_mem_init(bio, buf, cap)` (`bio_mem.cc:mem_new`):
returns `0#32` on `bio = 0#64 ∨ buf = 0#64` (`m` untouched); otherwise initializes uninitialized
`region bioPtr 40` to `{ buf := bufPtr, cap := cap, rd := 0, wr := 0, flags := 1, eof := 0 }`
without dereferencing `bufPtr`, returning `1#32`. -/
def bsslBioMemInitSpec : Spec [i64, i64, i64] [i32] :=
  fun (bioPtr, bufPtr, cap, ()) m Q _ =>
    if bioPtr = 0#64 ∨ bufPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (R : Mem 64 → Prop),
        (region bioPtr 40 ⋆ R) m ∧
        ∀ m',
          (Eq ((BSSL_BIO_MEM.mk bufPtr cap 0#64 0#64 1#32 0#32).At bioPtr) ⋆ R) m' →
          Q (1#32, ()) m'

/-- Specification of `bssl_bio_mem_bwrite(b, d, l)` (`bio_mem.cc:mem_write_ex`):
- `b = 0 ∨ d = 0 ∨ l < 0`: returns `-1#32` (`m` untouched);
- `l = 0`: returns `0#32` (`m` untouched);
- `bio.buf = 0`: returns `-1#32` (`m` untouched, no buffer/`d` ownership required);
- `bio.cap ≤ wr0`: resets `rd = wr = 0` when `bio.rd = bio.wr` and returns `-1#32`;
- otherwise appends `n = min l.toNat (buf.length - wr0)` bytes from `d` (RAM in `R` or `.rodata`)
  into `bio.buf[wr0..wr0 + n)` and returns `BitVec.ofNat 32 n`. -/
def bsslBioMemBwriteSpec (ro : RoState) : Spec [i64, i64, i32] [i32] :=
  fun (b, d, l, ()) m Q _ =>
    if b = 0#64 ∨ d = 0#64 ∨ l.slt 0#32 then
      Q (-1#32, ()) m
    else if l = 0#32 then
      Q (0#32, ()) m
    else
      ∃ (bio : BSSL_BIO_MEM) (R0 : Mem 64 → Prop),
        (Eq (bio.At b) ⋆ R0) m ∧
        if bio.buf = 0#64 then
          Q (-1#32, ()) m
        else
          let rd0 := if bio.rd = bio.wr then 0 else bio.rd.toNat
          let wr0 := if bio.rd = bio.wr then 0 else bio.wr.toNat
          if bio.cap.toNat ≤ wr0 then
            let bio' := { bio with rd := BitVec.ofNat 64 rd0, wr := BitVec.ofNat 64 wr0 }
            ∀ m', (Eq (bio'.At b) ⋆ R0) m' → Q (-1#32, ()) m'
          else
            ∃ (buf src : List UInt8) (R : Mem 64 → Prop),
              BioMemWf bio buf ∧
              src.length = l.toNat ∧
              (BioMemState b bio buf ⋆ R) m ∧
              BioFrameBytesReadable ro m R d src ∧
              let n := min l.toNat (buf.length - wr0)
              let buf' := buf.take wr0 ++ src.take n ++ buf.drop (wr0 + n)
              let bio' := { bio with rd := BitVec.ofNat 64 rd0, wr := BitVec.ofNat 64 (wr0 + n) }
              ∀ m', BioMemWf bio' buf' → (BioMemState b bio' buf' ⋆ R) m' →
                Q (BitVec.ofNat 32 n, ()) m'

/-- Specification of `bssl_bio_mem_bread(b, d, l)` (`bio_mem.cc:mem_read`):
- `b = 0 ∨ d = 0 ∨ l < 0`: returns `-1#32` (`m` untouched);
- `l = 0`: returns `0#32` (`m` untouched);
- `bio.buf = 0 ∨ bio.wr < bio.rd`: returns `-1#32` (`m` untouched, no buffer/`d` ownership needed);
- `avail = 0`: returns `0#32` if `bio.eof ≠ 0` else `-1#32` (`m` untouched);
- `avail > 0`: copies `n = min l.toNat avail` bytes into uninitialized `region d n` (preserving
  any caller-framed tail in `R`), advances `rd` (resetting `rd = wr = 0` on drain), returns `n`. -/
def bsslBioMemBreadSpec : Spec [i64, i64, i32] [i32] :=
  fun (b, d, l, ()) m Q _ =>
    if b = 0#64 ∨ d = 0#64 ∨ l.slt 0#32 then
      Q (-1#32, ()) m
    else if l = 0#32 then
      Q (0#32, ()) m
    else
      ∃ (bio : BSSL_BIO_MEM) (R0 : Mem 64 → Prop),
        (Eq (bio.At b) ⋆ R0) m ∧
        if bio.buf = 0#64 ∨ bio.wr.ult bio.rd then
          Q (-1#32, ()) m
        else
          let avail := bio.wr.toNat - bio.rd.toNat
          if avail = 0 then
            Q (if bio.eof ≠ 0#32 then 0#32 else -1#32, ()) m
          else
            let n := min l.toNat avail
            ∃ (buf : List UInt8) (R : Mem 64 → Prop),
              BioMemWf bio buf ∧
              (BioMemState b bio buf ⋆ region d n ⋆ R) m ∧
              let bio' :=
                if bio.rd.toNat + n = bio.wr.toNat then { bio with rd := 0#64, wr := 0#64 }
                else { bio with rd := BitVec.ofNat 64 (bio.rd.toNat + n) }
              ∀ m', BioMemWf bio' buf →
                (BioMemState b bio' buf ⋆ Eq (((buf.drop bio.rd.toNat).take n).At d) ⋆ R) m' →
                Q (BitVec.ofNat 32 n, ()) m'

/-- Specification of `bssl_bio_mem_bwrite_ex(b, in, inl, written)` (`bio_mem.cc:mem_write`):
clears `*written = 0` when `written ≠ 0` (accepting `region wrPtr 8`), rejects `inl > 2^31 - 1`
with `0#32`, delegates to `bsslBioMemBwriteSpec ro` (covering `b = 0`, `in = 0`, `bio.buf = 0`,
and `.rodata`), and writes `*written = rc` on `rc ≥ 0`. -/
def bsslBioMemBwriteExSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (b, inPtr, inl, wrPtr, ()) m Q _ =>
    if wrPtr = 0#64 then
      if 2147483647 < inl.toNat then
        Q (0#32, ()) m
      else
        bsslBioMemBwriteSpec ro (b, inPtr, BitVec.setWidth 32 inl, ()) m
          (fun (rc, ()) m1 => Q (if rc.slt 0#32 then 0#32 else 1#32, ()) m1)
          (fun _ _ _ _ => False)
    else
      ∃ (R0 : Mem 64 → Prop),
        (region wrPtr 8 ⋆ R0) m ∧
        ∀ m0, (cell64 wrPtr 0#64 ⋆ R0) m0 →
          if 2147483647 < inl.toNat then
            Q (0#32, ()) m0
          else
            bsslBioMemBwriteSpec ro (b, inPtr, BitVec.setWidth 32 inl, ()) m0
              (fun (rc, ()) m1 =>
                if rc.slt 0#32 then
                  Q (0#32, ()) m1
                else
                  ∃ (R1 : Mem 64 → Prop),
                    (cell64 wrPtr 0#64 ⋆ R1) m1 ∧
                    ∀ m2, (cell64 wrPtr (BitVec.signExtend 64 rc) ⋆ R1) m2 → Q (1#32, ()) m2)
              (fun _ _ _ _ => False)

/-- Specification of `bssl_bio_mem_bputs(b, s)` (`bio_mem.cc:mem_puts`):
rejects `b = 0 ∨ s = 0` with `-1#32`; otherwise scans up to `65536` non-NUL bytes from `s`
(RAM or `.rodata` via `BytesReadable`) and delegates to `bsslBioMemBwriteSpec ro` (covering
`bio.buf = 0`, full buffer, and partial writes). -/
def bsslBioMemBputsSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (b, s, ()) m Q _ =>
    if b = 0#64 ∨ s = 0#64 then
      Q (-1#32, ()) m
    else
      ∃ (strBs : List UInt8) (n : Nat),
        n = min 65536 (strBs.takeWhile (· != (0 : UInt8))).length ∧
        (n < 65536 → strBs[n]? = some (0 : UInt8)) ∧
        n ≤ strBs.length ∧
        strBs.length ≤ 2 ^ 64 ∧
        BytesReadable ro m s strBs ∧
        bsslBioMemBwriteSpec ro (b, s, BitVec.ofNat 32 n, ()) m Q (fun _ _ _ _ => False)

/-- Specification of `bssl_bio_mem_bgets(b, s, l)` (`bio_mem.cc:mem_gets`):
- `b = 0 ∨ s = 0 ∨ l ≤ 0`: returns `-1#32` (`m` untouched);
- `l = 1`: writes NUL byte `s[0] := 0` and returns `0#32`;
- `bio.buf = 0 ∨ bio.wr < bio.rd`: returns `-1#32` (`m` untouched);
- `avail = 0`: returns `0#32` if `bio.eof ≠ 0` else `-1#32` (`m` untouched);
- `avail > 0`: copies up to `min (l - 1) avail` bytes stopping right after the first `'\n'` (`10`),
  appends a NUL terminator into `region s (n + 1)`, updates `rd` (resetting on drain), returns `n`.
-/
def bsslBioMemBgetsSpec : Spec [i64, i64, i32] [i32] :=
  fun (b, s, l, ()) m Q _ =>
    if b = 0#64 ∨ s = 0#64 ∨ l.sle 0#32 then
      Q (-1#32, ()) m
    else if l = 1#32 then
      ∃ (R : Mem 64 → Prop),
        (region s 1 ⋆ R) m ∧
        ∀ m', (cell (t := i8) s 0#8 ⋆ R) m' → Q (0#32, ()) m'
    else
      ∃ (bio : BSSL_BIO_MEM) (R0 : Mem 64 → Prop),
        (Eq (bio.At b) ⋆ R0) m ∧
        if bio.buf = 0#64 ∨ bio.wr.ult bio.rd then
          Q (-1#32, ()) m
        else
          let avail := bio.wr.toNat - bio.rd.toNat
          if avail = 0 then
            Q (if bio.eof ≠ 0#32 then 0#32 else -1#32, ()) m
          else
            ∃ (buf : List UInt8) (R : Mem 64 → Prop),
              BioMemWf bio buf ∧
              let slice := (buf.drop bio.rd.toNat).take (min (l.toNat - 1) avail)
              let taken := takeUpToInclusive slice 10
              let n := taken.length
              (BioMemState b bio buf ⋆ region s (n + 1) ⋆ R) m ∧
              let bio' :=
                if bio.rd.toNat + n = bio.wr.toNat then { bio with rd := 0#64, wr := 0#64 }
                else { bio with rd := BitVec.ofNat 64 (bio.rd.toNat + n) }
              ∀ m', BioMemWf bio' buf →
                (BioMemState b bio' buf ⋆ Eq ((taken ++ [(0 : UInt8)]).At s) ⋆ R) m' →
                Q (BitVec.ofNat 32 n, ()) m'

/-- Specification of `bssl_bio_mem_ctrl(b, cmd, larg, parg)` (`bio_mem.cc:mem_ctrl`):
handles `b = 0#64` (`0#64`), `RESET (1)`, `EOF (2)`, `SET_CLOSE (9)`, `PENDING (10)` (with
`wr < rd → 0#64`), `FLUSH (11)`, and unknown commands (`0#64`). -/
def bsslBioMemCtrlSpec : Spec [i64, i32, i64, i64] [i64] :=
  fun (b, cmd, larg, _, ()) m Q _ =>
    if b = 0#64 then
      Q (0#64, ()) m
    else
      ∃ (bio : BSSL_BIO_MEM) (R : Mem 64 → Prop),
        (Eq (bio.At b) ⋆ R) m ∧
        if cmd = 1#32 then
          ∀ m', (Eq (({ bio with rd := 0#64, wr := 0#64, eof := 0#32 }).At b) ⋆ R) m' →
            Q (1#64, ()) m'
        else if cmd = 2#32 then
          Q (if bio.wr = bio.rd ∧ bio.eof ≠ 0#32 then 1#64 else 0#64, ()) m
        else if cmd = 9#32 then
          ∀ m', (Eq (({ bio with eof := BitVec.setWidth 32 larg }).At b) ⋆ R) m' →
            Q (1#64, ()) m'
        else if cmd = 10#32 then
          Q (if bio.wr.ult bio.rd then 0#64 else bio.wr - bio.rd, ()) m
        else if cmd = 11#32 then
          Q (1#64, ()) m
        else
          Q (0#64, ()) m

/-- Specification of `bssl_bio_mem_callback_ctrl(b, cmd, fp)` (`bio_mem.cc:mem_ctrl`):
pure no-op returning `0#64` without touching memory. -/
def bsslBioMemCallbackCtrlSpec : Spec [i64, i32, i64] [i64] :=
  fun (_, _, _, ()) m Q _ => Q (0#64, ()) m

/-- Specification of `bssl_bio_s_mem()` (`bio_mem.cc:BIO_s_mem`): returns `.data.rel.ro`
address of `k_bio_mem_method`. -/
def bsslBioSMemSpec (ro : RoState) : Spec [] [i64] :=
  roSymGetterSpec ro "k_bio_mem_method__ro_bytes"

/-! ## 3. Canonical `SpecEntry` Table (`Src/Crypto/Bio/BioMem.lean` 1-to-1) -/

/-- Canonical `SpecEntry` table matching all `11` functions in `Src.Crypto.Bio.BioMem` 1-to-1. -/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"bssl_bio_mem_create", [i64], [i32], bsslBioMemCreateSpec, true⟩
  , ⟨"bssl_bio_mem_destroy", [i64], [i32], bsslBioMemDestroySpec, true⟩
  , ⟨"bssl_bio_mem_init", [i64, i64, i64], [i32], bsslBioMemInitSpec, true⟩
  , ⟨"bssl_bio_mem_bwrite", [i64, i64, i32], [i32], bsslBioMemBwriteSpec ro, true⟩
  , ⟨"bssl_bio_mem_bread", [i64, i64, i32], [i32], bsslBioMemBreadSpec, true⟩
  , ⟨"bssl_bio_mem_bwrite_ex", [i64, i64, i64, i64], [i32], bsslBioMemBwriteExSpec ro, true⟩
  , ⟨"bssl_bio_mem_bputs", [i64, i64], [i32], bsslBioMemBputsSpec ro, true⟩
  , ⟨"bssl_bio_mem_bgets", [i64, i64, i32], [i32], bsslBioMemBgetsSpec, true⟩
  , ⟨"bssl_bio_mem_ctrl", [i64, i32, i64, i64], [i64], bsslBioMemCtrlSpec, true⟩
  , ⟨"bssl_bio_mem_callback_ctrl", [i64, i32, i64], [i64], bsslBioMemCallbackCtrlSpec, true⟩
  , ⟨"bssl_bio_s_mem", [], [i64], bsslBioSMemSpec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
