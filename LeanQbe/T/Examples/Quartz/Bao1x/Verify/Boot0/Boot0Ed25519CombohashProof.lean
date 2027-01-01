/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CombohashBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CombohashDrivers
import LeanQbe.T.OpsLemmas

/-!
# Phase-2B Tier-4A Shard 3: `Sha512::finalize` (`0x6000_6d02`) & Concrete Non-Vacuity Witness
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CombohashProof`)

Re-exports all R82-compatible `CombohashDriver` definitions and all 4 strictly `<= std3`
machine-code verification headlines for the official `93,296`-byte `v0.10.0` `bao1x-boot0.img`:
1. `bao1xBoot0_combohash_sha256_compress_block_correct` (`0x6001_3ccc`, `30` insns)
2. `bao1xBoot0_combohash_sha512_compress_blocks_correct` (`0x6001_3d22`, `62` insns)
3. `bao1xBoot0_sha512_finalize_correct` (`0x6000_6d02`, `193` insns)
4. `bao1xBoot0_combohash_drivers_nonvacuous` (concrete zero-hypothesis witness for all 3 drivers)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open CombohashDriver

public section

/-! ## 5c. `Sha512::finalize` (`0x6000_6d02`, `193` insns) Traces & Sub-Proofs -/

private noncomputable def tr_fin_sav_p1 : List (BitVec 32 × Nat × Operation) :=
  [(0x60006d02#32, 2, .ADDI .sp .sp (.int64 (-240))), (0x60006d04#32, 2, .SW .ra ⟨.sp, .int64 236⟩),
   (0x60006d06#32, 2, .SW .s0 ⟨.sp, .int64 232⟩), (0x60006d08#32, 2, .SW .s1 ⟨.sp, .int64 228⟩),
   (0x60006d0a#32, 2, .SW .s2 ⟨.sp, .int64 224⟩), (0x60006d0c#32, 2, .SW .s3 ⟨.sp, .int64 220⟩),
   (0x60006d0e#32, 2, .SW .s4 ⟨.sp, .int64 216⟩), (0x60006d10#32, 2, .SW .s5 ⟨.sp, .int64 212⟩),
   (0x60006d12#32, 2, .SW .s6 ⟨.sp, .int64 208⟩), (0x60006d14#32, 2, .SW .s7 ⟨.sp, .int64 204⟩),
   (0x60006d16#32, 2, .SW .s8 ⟨.sp, .int64 200⟩), (0x60006d18#32, 2, .SW .s9 ⟨.sp, .int64 196⟩),
   (0x60006d1a#32, 2, .ADD .s8 .x0 .a1), (0x60006d1c#32, 2, .ADD .s2 .x0 .a0),
   (0x60006d1e#32, 4, .ADDI .s3 .a1 (.int64 32)), (0x60006d22#32, 2, .ADDI .a0 .sp (.int64 4)),
   (0x60006d24#32, 4, .ADDI .a2 .x0 (.int64 64)), (0x60006d28#32, 2, .ADDI .a1 .x0 (.int64 0)),
   (0x60006d2a#32, 4, .AUIPC .ra (.int64 13)), (0x60006d2e#32, 4, .JALR .ra .ra (.int64 210))]
private noncomputable def tr_fin_lwbl : List (BitVec 32 × Nat × Operation) :=
  [(0x60006d36#32, 4, .LW .t2 ⟨.s8, .int64 8⟩), (0x60006d3a#32, 4, .LW .t1 ⟨.s8, .int64 12⟩),
   (0x60006d3e#32, 4, .LW .t3 ⟨.s8, .int64 16⟩), (0x60006d42#32, 4, .LW .t0 ⟨.s8, .int64 20⟩)]
private noncomputable def tr_fin_bl1 : List (BitVec 32 × Nat × Operation) :=
  [(0x60006d46#32, 2, .LUI .a4 (.int64 16)), (0x60006d48#32, 4, .ADDI .a6 .x0 (.int64 128)),
   (0x60006d4c#32, 4, .ADDI .a7 .x0 (.int64 127)),
     (0x60006d50#32, 4, .ADDI .a4 .a4 (.int64 (-256))),
   (0x60006d54#32, 4, .SRLI .t4 .t3 22), (0x60006d58#32, 4, .SLLI .a2 .t0 10),
   (0x60006d5c#32, 4, .SRLI .s4 .t1 22), (0x60006d60#32, 4, .SLLI .s0 .t3 10),
   (0x60006d64#32, 4, .SRLI .a1 .t2 22), (0x60006d68#32, 4, .SLLI .s1 .t1 10),
   (0x60006d6c#32, 4, .SLLI .a5 .t2 10), (0x60006d70#32, 4, .SLLI .a3 .s5 3),
   (0x60006d74#32, 2, .SLLI .t2 .t2 2), (0x60006d76#32, 4, .SLLI .t5 .s5 27),
   (0x60006d7a#32, 2, .SLLI .t1 .t1 2), (0x60006d7c#32, 2, .SLLI .t3 .t3 2),
   (0x60006d7e#32, 2, .SLLI .t0 .t0 2), (0x60006d80#32, 4, .OR .t6 .a5 .a3),
   (0x60006d84#32, 4, .AND .a3 .t2 .a4), (0x60006d88#32, 2, .SRLI .a5 .a5 24),
   (0x60006d8a#32, 4, .AND .a0 .t1 .a4), (0x60006d8e#32, 4, .OR .t1 .a3 .a5),
   (0x60006d92#32, 4, .SRLI .a5 .s1 24), (0x60006d96#32, 4, .AND .a3 .t3 .a4),
   (0x60006d9a#32, 4, .OR .t2 .a0 .a5), (0x60006d9e#32, 4, .SRLI .a5 .s0 24),
   (0x60006da2#32, 4, .AND .a0 .t0 .a4), (0x60006da6#32, 2, .OR .a3 .a3 .a5),
   (0x60006da8#32, 4, .SRLI .a5 .a2 24), (0x60006dac#32, 4, .OR .t0 .a0 .a5),
   (0x60006db0#32, 4, .ADD .t3 .s3 .s5)]
private noncomputable def tr_fin_bl2 : List (BitVec 32 × Nat × Operation) :=
  [(0x60006db4#32, 4, .OR .a2 .a2 .t4), (0x60006db8#32, 4, .OR .s0 .s0 .s4),
   (0x60006dbc#32, 2, .OR .s1 .s1 .a1), (0x60006dbe#32, 2, .SLLI .a1 .a1 24),
   (0x60006dc0#32, 2, .SLLI .s4 .s4 24), (0x60006dc2#32, 2, .SLLI .t4 .t4 24),
   (0x60006dc4#32, 4, .AND .a0 .t6 .a4), (0x60006dc8#32, 2, .AND .s1 .s1 .a4),
   (0x60006dca#32, 2, .AND .s0 .s0 .a4), (0x60006dcc#32, 2, .AND .a2 .a2 .a4),
   (0x60006dce#32, 2, .SLLI .a0 .a0 8), (0x60006dd0#32, 4, .OR .a4 .t5 .t1),
   (0x60006dd4#32, 2, .SLLI .s1 .s1 8), (0x60006dd6#32, 4, .OR .a1 .a1 .t2),
   (0x60006dda#32, 2, .SLLI .s0 .s0 8), (0x60006ddc#32, 4, .OR .a3 .s4 .a3),
   (0x60006de0#32, 2, .SLLI .a2 .a2 8), (0x60006de2#32, 4, .OR .a5 .t4 .t0),
   (0x60006de6#32, 4, .OR .s9 .a4 .a0), (0x60006dea#32, 4, .OR .s7 .a1 .s1),
   (0x60006dee#32, 4, .OR .s6 .a3 .s0), (0x60006df2#32, 4, .OR .s4 .a5 .a2)]
private noncomputable def tr_fin_ms2 : List (BitVec 32 × Nat × Operation) :=
  [(0x60006dfe#32, 4, .ADDI .a0 .t3 (.int64 1)), (0x60006e02#32, 4, .XORI .a2 .s5 (.int64 127)),
   (0x60006e06#32, 2, .ADDI .a1 .x0 (.int64 0)), (0x60006e08#32, 4, .AUIPC .ra (.int64 13)),
   (0x60006e0c#32, 4, .JALR .ra .ra (.int64 (-12)))]
private noncomputable def tr_fin_brB1 : List (BitVec 32 × Nat × Operation) :=
  [(0x60006e1c#32, 4, .LW .s5 ⟨.s8, .int64 24⟩), (0x60006e20#32, 2, .ADDI .a2 .x0 (.int64 1)),
   (0x60006e22#32, 2, .ADD .a0 .x0 .s5), (0x60006e24#32, 2, .ADD .a1 .x0 .s3),
   (0x60006e26#32, 4, .AUIPC .ra (.int64 13)), (0x60006e2a#32, 4, .JALR .ra .ra (.int64 (-260)))]
private noncomputable def tr_fin_brB2 : List (BitVec 32 × Nat × Operation) :=
  [(0x60006e2e#32, 2, .ADDI .a0 .sp (.int64 68)), (0x60006e30#32, 4, .ADDI .a2 .x0 (.int64 112)),
   (0x60006e34#32, 2, .ADDI .a1 .x0 (.int64 0)), (0x60006e36#32, 4, .AUIPC .ra (.int64 13)),
   (0x60006e3a#32, 4, .JALR .ra .ra (.int64 (-58)))]
private noncomputable def tr_fin_sb16 : List (BitVec 32 × Nat × Operation) :=
  [(0x60006e3e#32, 4, .SRLI .a6 .s9 24), (0x60006e42#32, 4, .SRLI .a1 .s9 16),
   (0x60006e46#32, 4, .SRLI .a2 .s9 8), (0x60006e4a#32, 4, .SRLI .a7 .s7 24),
   (0x60006e4e#32, 4, .SRLI .a4 .s7 16), (0x60006e52#32, 4, .SRLI .a5 .s7 8),
   (0x60006e56#32, 4, .SRLI .s1 .s6 24), (0x60006e5a#32, 4, .SRLI .s0 .s6 16),
   (0x60006e5e#32, 4, .SRLI .a0 .s6 8), (0x60006e62#32, 4, .SRLI .a3 .s4 24),
   (0x60006e66#32, 4, .SB .s9 ⟨.sp, .int64 192⟩), (0x60006e6a#32, 4, .SB .a2 ⟨.sp, .int64 193⟩),
   (0x60006e6e#32, 4, .SB .a1 ⟨.sp, .int64 194⟩), (0x60006e72#32, 4, .SB .a6 ⟨.sp, .int64 195⟩),
   (0x60006e76#32, 4, .SRLI .a1 .s4 16), (0x60006e7a#32, 4, .SB .s7 ⟨.sp, .int64 188⟩),
   (0x60006e7e#32, 4, .SB .a5 ⟨.sp, .int64 189⟩), (0x60006e82#32, 4, .SB .a4 ⟨.sp, .int64 190⟩),
   (0x60006e86#32, 4, .SB .a7 ⟨.sp, .int64 191⟩), (0x60006e8a#32, 4, .SRLI .a2 .s4 8),
   (0x60006e8e#32, 4, .SB .s6 ⟨.sp, .int64 184⟩), (0x60006e92#32, 4, .SB .a0 ⟨.sp, .int64 185⟩),
   (0x60006e96#32, 4, .SB .s0 ⟨.sp, .int64 186⟩), (0x60006e9a#32, 4, .SB .s1 ⟨.sp, .int64 187⟩),
   (0x60006e9e#32, 4, .SB .s4 ⟨.sp, .int64 180⟩), (0x60006ea2#32, 4, .SB .a2 ⟨.sp, .int64 181⟩),
   (0x60006ea6#32, 4, .SB .a1 ⟨.sp, .int64 182⟩), (0x60006eaa#32, 4, .SB .a3 ⟨.sp, .int64 183⟩)]
private noncomputable def tr_fin_brB3 : List (BitVec 32 × Nat × Operation) :=
  [(0x60006eae#32, 2, .ADDI .a1 .sp (.int64 68)), (0x60006eb0#32, 2, .ADDI .a2 .x0 (.int64 1)),
   (0x60006eb2#32, 2, .ADD .a0 .x0 .s5), (0x60006eb4#32, 2, .JAL .x0 (.int64 26)),
   (0x60006ece#32, 4, .AUIPC .ra (.int64 13)), (0x60006ed2#32, 4, .JALR .ra .ra (.int64 (-428)))]
private noncomputable def tr_fin_brA : List (BitVec 32 × Nat × Operation) :=
  [(0x60006eba#32, 4, .SW .s4 ⟨.s8, .int64 144⟩), (0x60006ebe#32, 4, .SW .s6 ⟨.s8, .int64 148⟩),
   (0x60006ec2#32, 4, .SW .s7 ⟨.s8, .int64 152⟩), (0x60006ec6#32, 4, .SW .s9 ⟨.s8, .int64 156⟩),
   (0x60006eca#32, 2, .ADDI .a2 .x0 (.int64 1)), (0x60006ecc#32, 2, .ADD .a1 .x0 .s3),
   (0x60006ece#32, 4, .AUIPC .ra (.int64 13)), (0x60006ed2#32, 4, .JALR .ra .ra (.int64 (-428)))]
private noncomputable def tr_fin_cp1 : List (BitVec 32 × Nat × Operation) :=
  [(0x60006f3c#32, 2, .ADDI .a0 .sp (.int64 68)), (0x60006f3e#32, 2, .ADDI .a1 .sp (.int64 4)),
   (0x60006f40#32, 4, .ADDI .a2 .x0 (.int64 64)), (0x60006f44#32, 4, .AUIPC .ra (.int64 13)),
   (0x60006f48#32, 4, .JALR .ra .ra (.int64 (-336)))]
private noncomputable def tr_fin_cp2 : List (BitVec 32 × Nat × Operation) :=
  [(0x60006f4c#32, 2, .ADDI .a1 .sp (.int64 68)), (0x60006f4e#32, 4, .ADDI .a2 .x0 (.int64 64)),
   (0x60006f52#32, 2, .ADD .a0 .x0 .s2), (0x60006f54#32, 4, .AUIPC .ra (.int64 13)),
   (0x60006f58#32, 4, .JALR .ra .ra (.int64 (-352)))]
private noncomputable def tr_fin_ep : List (BitVec 32 × Nat × Operation) :=
  [(0x60006f5c#32, 2, .LW .ra ⟨.sp, .int64 236⟩), (0x60006f5e#32, 2, .LW .s0 ⟨.sp, .int64 232⟩),
   (0x60006f60#32, 2, .LW .s1 ⟨.sp, .int64 228⟩), (0x60006f62#32, 2, .LW .s2 ⟨.sp, .int64 224⟩),
   (0x60006f64#32, 2, .LW .s3 ⟨.sp, .int64 220⟩), (0x60006f66#32, 2, .LW .s4 ⟨.sp, .int64 216⟩),
   (0x60006f68#32, 2, .LW .s5 ⟨.sp, .int64 212⟩), (0x60006f6a#32, 2, .LW .s6 ⟨.sp, .int64 208⟩),
   (0x60006f6c#32, 2, .LW .s7 ⟨.sp, .int64 204⟩), (0x60006f6e#32, 2, .LW .s8 ⟨.sp, .int64 200⟩),
   (0x60006f70#32, 2, .LW .s9 ⟨.sp, .int64 196⟩), (0x60006f72#32, 2, .ADDI .sp .sp (.int64 240))]
private noncomputable def tr_fin_t1 : List (BitVec 32 × Nat × Operation) :=
  [(0x60006ed6#32, 4, .LW .a0 ⟨.s8, .int64 4⟩), (0x60006eda#32, 2, .ADDI .a2 .x0 (.int64 8))]
private noncomputable def tr_fin_t2 : List (BitVec 32 × Nat × Operation) :=
  [(0x60006edc#32, 4, .SB .x0 ⟨.s8, .int64 160⟩), (0x60006ee0#32, 2, .ADD .a1 .x0 .a0)]
private noncomputable def tr_fin_t3 : List (BitVec 32 × Nat × Operation) :=
  [(0x60006eea#32, 4, .LW .a0 ⟨.s8, .int64 0⟩), (0x60006eee#32, 4, .SLLI .a2 .a1 3),
   (0x60006ef2#32, 2, .ADDI .a1 .sp (.int64 4)), (0x60006ef4#32, 4, .ADD .a6 .a1 .a2)]

private theorem chk_fin_1a :
    boot0CheckTrace tr_fin_sav_p1 ∧ boot0CheckTrace
      [(0x60006d32#32, 4, .LBU .s5 ⟨.s8, .int64 160⟩)] ∧
    boot0CheckTrace tr_fin_lwbl := by decide
private theorem chk_fin_1b : boot0CheckTrace tr_fin_bl1 := by decide
private theorem chk_fin_1c :
    boot0CheckTrace tr_fin_bl2 ∧ boot0CheckTrace [(0x60006df6#32, 4, .SB .a6 ⟨.t3, .int64 0⟩)] ∧
    boot0CheckTrace tr_fin_ms2 ∧
    boot0CheckTrace [(0x60006e10#32, 4, .ANDI .a0 .s5 (.int64 112)),
        (0x60006e14#32, 4, .ADDI .a1 .x0 (.int64 112))] := by decide
private theorem chk_fin_2a :
    boot0CheckTrace tr_fin_brB1 ∧ boot0CheckTrace tr_fin_brB2 ∧ boot0CheckTrace tr_fin_brB3 ∧
    boot0CheckTrace [(0x60006eb6#32, 4, .LW .a0 ⟨.s8, .int64 24⟩)] ∧ boot0CheckTrace tr_fin_brA :=
      by decide
private theorem chk_fin_2b : boot0CheckTrace tr_fin_sb16 := by decide
private theorem chk_fin_2c :
    boot0CheckTrace tr_fin_t1 ∧ boot0CheckTrace tr_fin_t2 ∧
    boot0CheckTrace [(0x60006ee6#32, 2, .ADDI .a1 .x0 (.int64 8))] ∧ boot0CheckTrace tr_fin_t3 ∧
    boot0CheckTrace tr_fin_cp1 ∧ boot0CheckTrace tr_fin_cp2 ∧ boot0CheckTrace tr_fin_ep := by decide

private theorem chk_fin_br :
    boot0FetchDecode 0x60006dfa#32 = some (4, ⟨.BEQ .s5 .a7 (.int64 34)⟩) ∧
    boot0FetchDecode 0x60006e18#32 = some (4, ⟨.BNE .a0 .a1 (.int64 158)⟩) ∧
    boot0FetchDecode 0x60006ee2#32 = some (4, ⟨.BLTU .a0 .a2 (.int64 6)⟩) ∧
    boot0FetchDecode 0x60006ee8#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 84)⟩) ∧
    boot0FetchDecode 0x60006f74#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private theorem chp_sep_pull2 {A B R : Mem 32 → Prop} : (A ⋆ (B ⋆ R)) = (B ⋆ (A ⋆ R)) :=
  Std.ExtHashMap.sep_comm_l A B R
private theorem chp_sep_pull3 {A B C R : Mem 32 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ R))) = (C ⋆ (A ⋆ (B ⋆ R))) := by rw [chp_sep_pull2 (A := B), chp_sep_pull2]
private theorem chp_sep_pull4 {A B C D R : Mem 32 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) = (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) := by
  rw [chp_sep_pull3 (A := B), chp_sep_pull2]
private theorem chp_sep_pull5 {A B C D E R : Mem 32 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) = (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) := by
  rw [chp_sep_pull4 (A := B), chp_sep_pull2]
private theorem chp_sep_pull6 {A B C D E F R : Mem 32 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ R)))))) = (F ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R)))))) := by
  rw [chp_sep_pull5 (A := B), chp_sep_pull2]
private theorem chp_sep_push3 {A B C R : Mem 32 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ R))) = (B ⋆ (C ⋆ (A ⋆ R))) := chp_sep_pull3.symm
private theorem chp_sep_push4 {A B C D R : Mem 32 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) = (B ⋆ (C ⋆ (D ⋆ (A ⋆ R)))) := chp_sep_pull4.symm
private theorem chp_sep_push5 {A B C D E R : Mem 32 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) = (B ⋆ (C ⋆ (D ⋆ (E ⋆ (A ⋆ R))))) := chp_sep_pull5.symm

private theorem chp_sram_shrink {b : BitVec 32} {n m : Nat} (h : InSramSpan b n) (hle : m ≤ n) :
    InSramSpan b m := ⟨h.1, Nat.le_trans (Nat.add_le_add_left hle _) h.2⟩

private theorem chp_hdr_nw {b : BitVec 32} (h : InSramSpan b 168) : b.toNat + 32 ≤ 2 ^ 32 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 32 ≤ 168) _)
    (Nat.lt_of_le_of_lt h.2 sram_top_lt_pow32_ch))

private theorem chp_rvCal_mem :
    .s2 ∈ rvCalleeSaved ∧ .s3 ∈ rvCalleeSaved ∧ .s8 ∈ rvCalleeSaved ∧
    .s10 ∈ rvCalleeSaved ∧ .s11 ∈ rvCalleeSaved := by
  simp only [rvCalleeSaved, List.mem_cons, or_true, true_or, and_self]

/-- Digest readout + two 64B SRAM `memcpy` copies + epilogue (`0x6000_6ed6..0x6000_6f74`). -/
private theorem sha512_finalize_tail (env : MmioEnv 32)
    (spBase hasherPtr outPtr ra origS10 origS11 : BitVec 32)
    (calW ownW hdrW outW pad2HiW : Nat → BitVec 32) (digF pad2LoF tailF : Nat → UInt8)
    (frame : Mem 32 → Prop) (st : MmioState 32)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem) (hPc : st.mach.pc = pc64 0x60006ed6#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 64#32)
    (hS2 : st.mach.data.regs.get .s2 = outPtr) (hS8 : st.mach.data.regs.get .s8 = hasherPtr)
    (hS10 : st.mach.data.regs.get .s10 = origS10) (hS11 : st.mach.data.regs.get .s11 = origS11)
    (hRaSlot : ownW 10 = ra) (hRaAl : ra.toNat % 2 = 0)
    (hHdr0 : hdrW 0 = HW_SEG_LKEY_MEM + 0x600#32) (hHdr1 : hdrW 1 = 16#32)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 304)
    (hHAl : hasherPtr.toNat % 4 = 0) (hHSram : InSramSpan hasherPtr 168)
    (hOAl : outPtr.toNat % 4 = 0) (hOSram : InSramSpan outPtr 64)
    (hMem : ((CryptoRegionV2.word (spBase + 48#32) 4 calW).asSep ⋆
      (CryptoRegionV2.byte (spBase + 68#32) 64 digF).asSep ⋆
      (CryptoRegionV2.byte (spBase + 132#32) 64 pad2LoF).asSep ⋆
      (CryptoRegionV2.word (spBase + 196#32) 16 pad2HiW).asSep ⋆
      (CryptoRegionV2.word (spBase + 260#32) 11 ownW).asSep ⋆
      (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
      (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF).asSep ⋆
      (CryptoRegionV2.word outPtr 16 outW).asSep ⋆ frame) st.mach.data.dmem) :
    ∃ (k : Nat) (st' : MmioState 32) (pfxR : List (MmioEvent 32))
      (rHi rLo calW' : Nat → BitVec 32) (tailF' : Nat → UInt8),
      Boot0Steps env k st st' ∧ st'.mach.pc = pc64 ra ∧ st'.mmioLog = pfxR ++ st.mmioLog ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      pfxR = (((List.range 8).map fun w =>
        [MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) (rHi w) 32,
         MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w)) (rLo w)
           32]).flatten).reverse ∧
      (let dBytes := (List.range 64).map fun idx =>
          let w := idx / 8; let b := idx % 8
          if b < 4 then UInt8.ofBitVec ((rLo w >>> (8 * b)).setWidth 8)
          else UInt8.ofBitVec ((rHi w >>> (8 * (b - 4))).setWidth 8);
        let dWords : Nat → BitVec 32 := fun j => bytesU32LEAt dBytes (4 * j);
        MemBytesAt st'.mach.data.dmem outPtr dBytes ∧
        ((CryptoRegionV2.word (spBase + 48#32) 4 calW').asSep ⋆
         (CryptoRegionV2.word (spBase + 68#32) 16 dWords).asSep ⋆
         (CryptoRegionV2.word (spBase + 132#32) 16 dWords).asSep ⋆
         (CryptoRegionV2.word (spBase + 196#32) 16 pad2HiW).asSep ⋆
         (CryptoRegionV2.word (spBase + 260#32) 11 ownW).asSep ⋆
         (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
         (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF').asSep ⋆
         Eq (dBytes.At outPtr) ⋆ frame) st'.mach.data.dmem) ∧
      st'.mach.data.regs.get .sp = spBase + 304#32 ∧
      rfCalleeRegs st'.mach.data.regs =
        ⟨ownW 9, ownW 8, ownW 7, ownW 6, ownW 5, ownW 4, ownW 3, ownW 2, ownW 1, ownW 0, origS10,
            origS11⟩ := by
  have hT2 := chk_fin_2c; have hBr := chk_fin_br; have hCM := chp_rvCal_mem
  have hHNw : hasherPtr.toNat + 32 ≤ 2 ^ 32 := chp_hdr_nw hHSram
  have hHSr32 : InSramSpan hasherPtr 32 := chp_sram_shrink hHSram (by decide)
  let outKeep := (CryptoRegionV2.word outPtr 16 outW).asSep ⋆ frame
  let hiKeep := (CryptoRegionV2.word (spBase + 196#32) 16 pad2HiW).asSep ⋆
    (CryptoRegionV2.word (spBase + 260#32) 11 ownW).asSep ⋆ outKeep
  let loStack := (CryptoRegionV2.word (spBase + 48#32) 4 calW).asSep ⋆
    (CryptoRegionV2.byte (spBase + 68#32) 64 digF).asSep ⋆
      (CryptoRegionV2.byte (spBase + 132#32) 64 pad2LoF).asSep
  let blkRest := loStack ⋆ hiKeep
  have hM0 : ((CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
      ((CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF).asSep ⋆ blkRest)) st.mach.data.dmem := by
    dsimp only [blkRest, loStack, hiKeep, outKeep]
    simp only [Std.ExtHashMap.sep_assoc] at hMem ⊢
    rw [chp_sep_pull6,
        chp_sep_pull6 (A := (CryptoRegionV2.word (spBase + 48#32) 4 calW).asSep)] at hMem
    exact hMem
  let rf0 := st.mach.data.regs
  let mHdr : CryptoMemV2 := ⟨.word hasherPtr 8 hdrW, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 rf0 [(.s8, .ptr 0 hasherPtr 0#32)]
  have hAg0 : r0.agrees mHdr rf0 := mkCryptoRegsV2_agrees mHdr rf0 _ fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, by rw [RVal.eval, BitVec.add_zero]; exact hS8, rfl⟩
  obtain ⟨_, u1, hB1, hL1, ⟨hP1, hR1, hM1⟩, _, hLy1, hD1Fn, hEq1⟩ := symV2_ckpt_layout env tr_fin_t1
    (cs0 := ⟨0x60006ed6#32, r0, mHdr⟩) hT2.1
    (frame := (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF).asSep ⋆ blkRest)
    (fun cs => (cs.pc, cs.mem, (cs.regs.get .a0).eval, (cs.regs.get .a2).eval,
          (cs.regs.get .sp).eval,
      (cs.regs.get .s2).eval, (cs.regs.get .s8).eval, (cs.regs.get .s10).eval,
        (cs.regs.get .s11).eval))
    (0x60006edc#32, mHdr, hdrW 1, 8#32, rf0.X2, rf0.X18, hasherPtr + 0#32, rf0.X26, rf0.X27)
    ⟨hPc, hAg0, cryptoMemV2_mk1_matches ⟨hHAl, hHNw⟩ hM0⟩
    ⟨hHSr32, trivial, trivial, trivial, trivial, trivial⟩ hLay rfl
  simp only [Prod.mk.injEq] at hEq1; rcases hEq1 with ⟨e1P, _, e1A0, e1A2, e1Sp, e1S2, e1S8, e1S10,
      e1S11⟩
  have hD1 : u1.mach.data.dmem = st.mach.data.dmem := hD1Fn (by decide)
  let rf1 := u1.mach.data.regs
  let mTf0 : CryptoMemV2 :=
    ⟨.byte (hasherPtr + 160#32) 8 tailF, .empty, .empty, .empty, .empty, .empty⟩
  let tailF' : Nat → UInt8 := fun j => if j == 0 then 0 else tailF j
  let mTf1 : CryptoMemV2 :=
    ⟨.byte (hasherPtr + 160#32) 8 tailF', .empty, .empty, .empty, .empty, .empty⟩
  let r1 := mkCryptoRegsV2 rf1 [(.s8, .ptr 0 (hasherPtr + 160#32) (-160#32))]
  have hAg1 : r1.agrees mTf0 rf1 := mkCryptoRegsV2_agrees mTf0 rf1 _ fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, by
      dsimp only [RVal.eval, rf1]; rw [(hR1 .s8).1, e1S8, BitVec.add_zero, BitVec.add_assoc]; simp,
      rfl⟩
  obtain ⟨_, u2, hB2, hL2, ⟨hP2, hR2, hM2⟩, _, hLy2, _, hEq2⟩ := symV2_ckpt_layout env tr_fin_t2
    (cs0 := ⟨0x60006edc#32, r1, mTf0⟩) hT2.2.1
    (frame := (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆ blkRest)
    (fun cs => (cs.pc, cs.mem, (cs.regs.get .a0).eval, (cs.regs.get .a2).eval,
      (cs.regs.get .sp).eval, (cs.regs.get .s2).eval, (cs.regs.get .s8).eval,
      (cs.regs.get .s10).eval, (cs.regs.get .s11).eval))
    (0x60006ee2#32, mTf1, rf1.X10, rf1.X12, rf1.X2, rf1.X18, hasherPtr + 160#32 + (-160#32),
      rf1.X26, rf1.X27)
    ⟨hP1.trans (congrArg pc64 e1P), hAg1, cryptoMemV2_mk1_matches
      (Nat.le_of_lt (bv32_nw_sram hHSram (by decide : 160 + 8 ≤ 168)))
      (hD1 ▸ chp_sep_pull2 ▸ hM0)⟩
    ⟨chSramSub hHSram (by decide : 160 + 8 ≤ 168), trivial, trivial, trivial, trivial,
      trivial⟩ hLy1 rfl
  simp only [Prod.mk.injEq] at hEq2
  rcases hEq2 with ⟨e2P, e2M, e2A0, e2A2, e2Sp, e2S2, e2S8, e2S10, e2S11⟩
  have hM2' := (cryptoMemV2_mk1_unmatch (e2M ▸ hM2)).2
  have h2A0 : u2.mach.data.regs.get .a0 = 16#32 := by
    rw [(hR2 .a0).1, e2A0]; change u1.mach.data.regs.get .a0 = _; rw [(hR1 .a0).1, e1A0, hHdr1]
  have h2A2 : u2.mach.data.regs.get .a2 = 8#32 := by
    rw [(hR2 .a2).1, e2A2]; change u1.mach.data.regs.get .a2 = _; rw [(hR1 .a2).1, e1A2]
  obtain ⟨u3, hS3, hL3, hP3, hR3, hD3⟩ :=
    boot0Step_bltu env (hP2.trans (congrArg pc64 e2P)) hBr.2.2.1 (by decide)
  rw [show (u2.mach.data.regs.get .a0).ult (u2.mach.data.regs.get .a2) = false by
    rw [h2A0, h2A2]; decide] at hP3; simp only [Bool.false_eq_true, ↓reduceIte] at hP3
  let rf3 := u3.mach.data.regs
  obtain ⟨u4, hB4, hL4, hP4, hD4, h4A0, h4A1, _, _, _, _, _, _, _, _, h4Sp, h4Cal⟩ :=
    mc_alu_seg env [(0x60006ee6#32, 2, .ADDI .a1 .x0 (.int64 8))] hT2.2.2.1 hP3 0x60006ee8#32
      rf3.X10 8#32 rf3.X12 rf3.X13 rf3.X14 rf3.X16 rf3.X17 rf3.X31 rf3.X8 rf3.X1 rf3.X2
      (rfCalleeRegs rf3) rfl
  obtain ⟨u5, hS5, hP5, hR5, hD5, hL5⟩ :=
    boot0Step_br_ex (env := env) .beq hP4 hBr.2.2.2.1 (fun _ => by decide)
  rw [show BrKind.beq.eval (u4.mach.data.regs.get .a0) (u4.mach.data.regs.get .x0) = false by
    rw [h4A0]; change BrKind.beq.eval (u3.mach.data.regs.get .a0) _ = _
    rw [hR3, h2A0, regFile_get_x0]; decide] at hP5
  simp only [Bool.false_eq_true, ↓reduceIte] at hP5
  have h5Sp : u5.mach.data.regs.get .sp = spBase + 64#32 := by
    rw [hR5, h4Sp]; change u3.mach.data.regs.get .sp = _; rw [hR3, (hR2 .sp).1, e2Sp]
    change u1.mach.data.regs.get .sp = _; rw [(hR1 .sp).1, e1Sp]; exact hSp
  have h5S2 : u5.mach.data.regs.get .s2 = outPtr := by
    rw [hR5, show u4.mach.data.regs.get .s2 = rf3.X18 from congrArg CalleeRegs.s2 h4Cal]
    change u3.mach.data.regs.get .s2 = _; rw [hR3, (hR2 .s2).1, e2S2]
    change u1.mach.data.regs.get .s2 = _; rw [(hR1 .s2).1, e1S2]; exact hS2
  have h5S8 : u5.mach.data.regs.get .s8 = hasherPtr := by
    rw [hR5, show u4.mach.data.regs.get .s8 = rf3.X24 from congrArg CalleeRegs.s8 h4Cal]
    change u3.mach.data.regs.get .s8 = _; rw [hR3, (hR2 .s8).1, e2S8, BitVec.add_assoc]; simp
  have h5S10 : u5.mach.data.regs.get .s10 = origS10 := by
    rw [hR5, show u4.mach.data.regs.get .s10 = rf3.X26 from congrArg CalleeRegs.s10 h4Cal]
    change u3.mach.data.regs.get .s10 = _; rw [hR3, (hR2 .s10).1, e2S10]
    change u1.mach.data.regs.get .s10 = _; rw [(hR1 .s10).1, e1S10]; exact hS10
  have h5S11 : u5.mach.data.regs.get .s11 = origS11 := by
    rw [hR5, show u4.mach.data.regs.get .s11 = rf3.X27 from congrArg CalleeRegs.s11 h4Cal]
    change u3.mach.data.regs.get .s11 = _; rw [hR3, (hR2 .s11).1, e2S11]
    change u1.mach.data.regs.get .s11 = _; rw [(hR1 .s11).1, e1S11]; exact hS11
  let rf5 := u5.mach.data.regs
  let r5 := mkCryptoRegsV2 rf5
    [(.s8, .ptr 0 hasherPtr 0#32), (.a1, .val 8#32), (.sp, .val (spBase + 64#32))]
  have hAg5 : r5.agrees mHdr rf5 := mkCryptoRegsV2_agrees mHdr rf5 _ fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, by rw [RVal.eval, BitVec.add_zero]; exact h5S8, rfl⟩
    · exact ⟨Reg.noConfusion, by dsimp only [RVal.eval, rf5]; rw [hR5]; exact h4A1, trivial⟩
    · exact ⟨Reg.noConfusion, by rw [RVal.eval]; exact h5Sp, trivial⟩
  obtain ⟨_, u6, hB6, hL6, ⟨hP6, hR6, _⟩, _, hLy6, hD6Fn, hEq6⟩ := symV2_ckpt_layout env tr_fin_t3
    (cs0 := ⟨0x60006eea#32, r5, mHdr⟩) hT2.2.2.2.1
    (frame := (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF').asSep ⋆ blkRest)
    (fun cs => (cs.pc, cs.mem, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
      (cs.regs.get .a6).eval, (cs.regs.get .sp).eval, (cs.regs.get .s2).eval,
      (cs.regs.get .s8).eval, (cs.regs.get .s10).eval, (cs.regs.get .s11).eval))
    (0x60006ef8#32, mHdr, hdrW 0, spBase + 64#32 + 4#32, spBase + 64#32 + 4#32 + 64#32,
      spBase + 64#32, rf5.X18, hasherPtr + 0#32, rf5.X26, rf5.X27)
    ⟨hP5, hAg5, cryptoMemV2_mk1_matches ⟨hHAl, hHNw⟩
      (by rw [hD5, hD4, hD3]; exact chp_sep_pull2 ▸ hM2')⟩
    ⟨hHSr32, trivial, trivial, trivial, trivial, trivial⟩ (hD5 ▸ hD4 ▸ hD3 ▸ hLy2) rfl
  simp only [Prod.mk.injEq] at hEq6
  rcases hEq6 with ⟨e6P, _, e6A0, e6A1, e6A6, e6Sp, e6S2, e6S8, e6S10, e6S11⟩
  have hD6 : u6.mach.data.dmem = u2.mach.data.dmem :=
    (hD6Fn (by decide)).trans (by rw [hD5, hD4, hD3])
  let hKeep := (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
    (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF').asSep
  let hiHKeep := hiKeep ⋆ hKeep
  let tailRest := (CryptoRegionV2.word (spBase + 48#32) 4 calW).asSep ⋆
    (CryptoRegionV2.byte (spBase + 132#32) 64 pad2LoF).asSep ⋆ hiHKeep
  obtain ⟨_, u7, pfxR, rHi, rLo, hBRo, hP7, hL7, hLy7, hPfxEq, hM7, h7Sp, h7S2, _, h7S10, h7S11⟩ :=
    sha512_finalize_readout_loop env (spBase + 68#32) tailRest digF u6 hLy6
      (hP6.trans (congrArg pc64 e6P))
      (by rw [(hR6 .a0).1, e6A0, hHdr0]) (by rw [(hR6 .a1).1, e6A1, BitVec.add_assoc]; rfl)
      (by rw [(hR6 .a6).1, e6A6, BitVec.add_assoc spBase 64#32 4#32]; rfl)
      (chSramSub hSpSram (by decide : 68 + 64 ≤ 304))
      (by
        rw [hD6]; have h1 : (loStack ⋆ hiHKeep) u2.mach.data.dmem := by
          dsimp only [blkRest] at hM2'; dsimp only [hiHKeep, hKeep]
          rw [← Std.ExtHashMap.sep_assoc,
            Std.ExtHashMap.sep_comm _ (CryptoRegionV2.word hasherPtr 8 hdrW).asSep,
              Std.ExtHashMap.sep_comm_l, Std.ExtHashMap.sep_comm _ hiKeep] at hM2'; exact hM2'
        dsimp only [loStack] at h1; dsimp only [tailRest]
        simp only [Std.ExtHashMap.sep_assoc] at h1 ⊢; rw [chp_sep_pull2] at h1; exact h1)
  let dFun : Nat → UInt8 := fun idx =>
    let w := idx / 8; let b := idx % 8
    if b < 4 then UInt8.ofBitVec ((rLo w >>> (8 * b)).setWidth 8) else UInt8.ofBitVec
      ((rHi w >>> (8 * (b - 4))).setWidth 8)
  let dBytes : List UInt8 := (List.range 64).map dFun
  let dWords : Nat → BitVec 32 := fun j => bytesU32LEAt dBytes (4 * j)
  let pad2LoW : Nat → BitVec 32 := fun j => bytesU32LEAt ((List.range 64).map pad2LoF) (4 * j)
  rw [byte_eq_word_bytesU32LEAt (spBase + 68#32) 16 dFun] at hM7
  let rf7 := u7.mach.data.regs
  have h7Sp' : u7.mach.data.regs.get .sp = spBase + 64#32 := h7Sp.trans ((hR6 .sp).1.trans e6Sp)
  have h7S2' := h7S2.trans ((hR6 .s2).1.trans (e6S2.trans h5S2))
  have h7S10' := h7S10.trans ((hR6 .s10).1.trans (e6S10.trans h5S10))
  have h7S11' := h7S11.trans ((hR6 .s11).1.trans (e6S11.trans h5S11))
  obtain ⟨c1, hBc1, hLc1, hPc1, hDc1, hc1A0, hc1A1, hc1A2, _, _, _, _, _, _, hc1Ra, hc1Sp, hc1C⟩ :=
    mc_alu_seg env tr_fin_cp1 hT2.2.2.2.2.1 hP7 PC_MEMCPY (rf7.X2 + 68#32) (rf7.X2 + 4#32) 64#32
      rf7.X13 rf7.X14 rf7.X16 rf7.X17 rf7.X31 rf7.X8 0x60006f4c#32 rf7.X2 (rfCalleeRegs rf7) rfl
  obtain ⟨_, c2, calW1, hBMc1, hLc2, hPc2, _, hSpc2, hCalc2, hLayc2, hMc2⟩ :=
    bao1xBoot0_memcpy_sram_correct env c1 hiHKeep (spBase + 48#32) (spBase + 132#32)
      (spBase + 68#32) 0x60006f4c#32 16 calW pad2LoW dWords (hDc1 ▸ hLy7) hPc1
      (by rw [hc1Sp]; change u7.mach.data.regs.get .sp = _; rw [h7Sp', BitVec.add_assoc]; rfl)
      (by rw [hc1A0]; change rf7.get .sp + 68#32 = _; rw [h7Sp', BitVec.add_assoc]; rfl)
      (by rw [hc1A1]; change rf7.get .sp + 4#32 = _; rw [h7Sp', BitVec.add_assoc]; rfl)
      hc1A2 hc1Ra (by decide) (by decide)
      (bv32_al_sram hSpSram (by decide : 48 ≤ 304) hSpAl (by decide))
      (chSramSub hSpSram (by decide : 48 + 16 ≤ 304))
      (bv32_al_sram hSpSram (by decide : 132 ≤ 304) hSpAl (by decide))
      (chSramSub hSpSram (by decide : 132 + 64 ≤ 304))
      (bv32_al_sram hSpSram (by decide : 68 ≤ 304) hSpAl (by decide))
      (bv32_nw_sram hSpSram (by decide : 68 + 64 ≤ 304))
      (by
        rw [hDc1]; dsimp only [tailRest] at hM7
        rw [byte_eq_word_bytesU32LEAt (spBase + 132#32) 16 pad2LoF,
            show 4 * 16 = 64 from rfl] at hM7
        dsimp only [dWords, dBytes, pad2LoW]
        simp only [Std.ExtHashMap.sep_assoc] at hM7 ⊢
        rw [chp_sep_push3] at hM7; exact hM7)
  let rfc2 := c2.mach.data.regs
  have hSpc2' : c2.mach.data.regs.get .sp = spBase + 64#32 := by rw [hSpc2, BitVec.add_assoc]; rfl
  have hS2c2 : c2.mach.data.regs.get .s2 = outPtr := by
    rw [hCalc2 .s2 hCM.1,
      show c1.mach.data.regs.get .s2 = rf7.X18 from congrArg CalleeRegs.s2 hc1C]; exact h7S2'
  obtain ⟨c3, hBc3, hLc3, hPc3, hDc3, hc3A0, hc3A1, hc3A2, _, _, _, _, _, _, hc3Ra, hc3Sp, hc3C⟩ :=
    mc_alu_seg env tr_fin_cp2 hT2.2.2.2.2.2.1 hPc2 PC_MEMCPY (0#32 + rfc2.X18) (rfc2.X2 + 68#32)
      64#32 rfc2.X13 rfc2.X14 rfc2.X16 rfc2.X17 rfc2.X31 rfc2.X8 0x60006f5c#32 rfc2.X2
      (rfCalleeRegs rfc2) rfl
  let cp2NoOut := (CryptoRegionV2.word (spBase + 68#32) 16 dWords).asSep ⋆
    (CryptoRegionV2.word (spBase + 196#32) 16 pad2HiW).asSep ⋆ hKeep ⋆ frame
  let cp2Rest := (CryptoRegionV2.word (spBase + 260#32) 11 ownW).asSep ⋆ cp2NoOut
  obtain ⟨_, c4, calW2, hBMc2, hLc4, hPc4, _, hSpc4, hCalc4, hLayc4, hMc4⟩ :=
    bao1xBoot0_memcpy_sram_correct env c3 cp2Rest (spBase + 48#32) outPtr (spBase + 132#32)
      0x60006f5c#32 16 calW1 outW dWords (hDc3 ▸ hLayc2) hPc3
      (by rw [hc3Sp]; change c2.mach.data.regs.get .sp = _; rw [hSpc2', BitVec.add_assoc]; rfl)
      (by rw [hc3A0, BitVec.zero_add]; exact hS2c2)
      (by rw [hc3A1]; change rfc2.get .sp + 68#32 = _; rw [hSpc2', BitVec.add_assoc]; rfl)
      hc3A2 hc3Ra (by decide) (by decide)
      (bv32_al_sram hSpSram (by decide : 48 ≤ 304) hSpAl (by decide))
      (chSramSub hSpSram (by decide : 48 + 16 ≤ 304))
      hOAl hOSram (bv32_al_sram hSpSram (by decide : 132 ≤ 304) hSpAl (by decide))
      (bv32_nw_sram hSpSram (by decide : 132 + 64 ≤ 304))
      (by
        rw [hDc3]
        have hA : hiHKeep = (CryptoRegionV2.word outPtr 16 outW).asSep ⋆
            ((CryptoRegionV2.word (spBase + 260#32) 11 ownW).asSep ⋆
             ((CryptoRegionV2.word (spBase + 196#32) 16 pad2HiW).asSep ⋆ (hKeep ⋆ frame))) := by
          dsimp only [hiHKeep, hiKeep, outKeep]; simp only [Std.ExtHashMap.sep_assoc]
          rw [Std.ExtHashMap.sep_comm frame hKeep, chp_sep_pull3,
              chp_sep_pull2 (A := (CryptoRegionV2.word (spBase + 196#32) 16 pad2HiW).asSep)]
        rw [hA] at hMc2; dsimp only [cp2Rest, cp2NoOut]
        simp only [Std.ExtHashMap.sep_assoc] at hMc2 ⊢
        rw [chp_sep_pull3 (A := (CryptoRegionV2.word (spBase + 132#32) 16 dWords).asSep),
            chp_sep_pull2 (A := (CryptoRegionV2.word (spBase + 68#32) 16 dWords).asSep)] at hMc2
        exact hMc2)
  let rfc4 := c4.mach.data.regs
  let mOwn : CryptoMemV2 :=
    ⟨.word (spBase + 260#32) 11 ownW, .empty, .empty, .empty, .empty, .empty⟩
  let rc4 := mkCryptoRegsV2 rfc4 [(.sp, .ptr 0 (spBase + 260#32) (-196#32))]
  have hAg4 : rc4.agrees mOwn rfc4 := mkCryptoRegsV2_agrees mOwn rfc4 _ fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, by
      dsimp only [RVal.eval, rfc4]; rw [hSpc4, BitVec.add_assoc spBase 48#32 16#32]
      rw [BitVec.add_assoc]; rfl, rfl⟩
  let epRest := (CryptoRegionV2.word (spBase + 48#32) 4 calW2).asSep ⋆
    (CryptoRegionV2.word outPtr 16 dWords).asSep ⋆
    (CryptoRegionV2.word (spBase + 132#32) 16 dWords).asSep ⋆ cp2NoOut
  obtain ⟨_, c5, hBEp, hLc5, ⟨hPc5, hRc5, _⟩, _, hLayc5, hDc5Fn, hEq5⟩ :=
    symV2_ckpt_layout env tr_fin_ep (cs0 := ⟨0x60006f5c#32, rc4, mOwn⟩) hT2.2.2.2.2.2.2
    (frame := epRest)
    (fun cs => (cs.pc, (cs.regs.get .ra).eval, (cs.regs.get .sp).eval, getCalleeRegs cs.regs))
    (0x60006f74#32, ownW 10, spBase + 260#32 + 44#32,
      ⟨ownW 9, ownW 8, ownW 7, ownW 6, ownW 5, ownW 4, ownW 3, ownW 2, ownW 1, ownW 0,
       rfc4.X26, rfc4.X27⟩)
    ⟨hPc4, hAg4, cryptoMemV2_mk1_matches
      ⟨bv32_al_sram hSpSram (by decide : 260 ≤ 304) hSpAl (by decide),
       Nat.le_of_lt (bv32_nw_sram hSpSram (by decide : 260 + 44 ≤ 304))⟩
      (by dsimp only [cp2Rest] at hMc4; dsimp only [epRest]
          simp only [Std.ExtHashMap.sep_assoc] at hMc4 ⊢; rw [chp_sep_pull4] at hMc4; exact hMc4)⟩
    ⟨chSramSub hSpSram (by decide : 260 + 44 ≤ 304), trivial, trivial, trivial, trivial,
      trivial⟩ hLayc4 rfl
  simp only [Prod.mk.injEq] at hEq5; rcases hEq5 with ⟨e5P, e5Ra, e5Sp, e5Cal⟩
  obtain ⟨c6, hRet, hLc6, hPc6, hRc6, hDc6⟩ := boot0Step_ret env (hPc5.trans (congrArg pc64 e5P))
    ((hRc5 .ra).1.trans (e5Ra.trans hRaSlot)) hRaAl hBr.2.2.2.2
  have hS10c4 : rfc4.X26 = origS10 := by
    change c4.mach.data.regs.get .s10 = _; rw [hCalc4 .s10 hCM.2.2.2.1,
        show c3.mach.data.regs.get .s10 = rfc2.X26 from congrArg CalleeRegs.s10 hc3C]
    change c2.mach.data.regs.get .s10 = _; rw [hCalc2 .s10 hCM.2.2.2.1,
        show c1.mach.data.regs.get .s10 = rf7.X26 from congrArg CalleeRegs.s10 hc1C]; exact h7S10'
  have hS11c4 : rfc4.X27 = origS11 := by
    change c4.mach.data.regs.get .s11 = _; rw [hCalc4 .s11 hCM.2.2.2.2,
        show c3.mach.data.regs.get .s11 = rfc2.X27 from congrArg CalleeRegs.s11 hc3C]
    change c2.mach.data.regs.get .s11 = _; rw [hCalc2 .s11 hCM.2.2.2.2,
        show c1.mach.data.regs.get .s11 = rf7.X27 from congrArg CalleeRegs.s11 hc1C]; exact h7S11'
  have hD6Eq : c6.mach.data.dmem = c4.mach.data.dmem := hDc6.trans (hDc5Fn (by decide))
  have hOutAt : MemBytesAt c6.mach.data.dmem outPtr dBytes := by
    rw [hD6Eq]; rw [wordRegionV2_bytesU32LEAt outPtr 16 dBytes (by simp [dBytes])] at hMc4
    exact memBytesAt_of_sep outPtr dBytes
      ((CryptoRegionV2.word (spBase + 48#32) 4 calW2).asSep ⋆
          (CryptoRegionV2.word (spBase + 132#32) 16 dWords).asSep ⋆ cp2Rest)
      _ (by simp [dBytes])
      (by simp only [Std.ExtHashMap.sep_assoc] at hMc4 ⊢; rw [chp_sep_pull2] at hMc4; exact hMc4)
  have hSepOut : ((CryptoRegionV2.word (spBase + 48#32) 4 calW2).asSep ⋆
      (CryptoRegionV2.word (spBase + 68#32) 16 dWords).asSep ⋆
      (CryptoRegionV2.word (spBase + 132#32) 16 dWords).asSep ⋆
      (CryptoRegionV2.word (spBase + 196#32) 16 pad2HiW).asSep ⋆
      (CryptoRegionV2.word (spBase + 260#32) 11 ownW).asSep ⋆
      (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
      (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF').asSep ⋆
      Eq (dBytes.At outPtr) ⋆ frame) c6.mach.data.dmem := by
    rw [hD6Eq]; rw [wordRegionV2_bytesU32LEAt outPtr 16 dBytes (by simp [dBytes])] at hMc4
    dsimp only [cp2Rest, cp2NoOut, hKeep] at hMc4
    simp only [Std.ExtHashMap.sep_assoc] at hMc4 ⊢
    rw [chp_sep_pull4 (A := Eq (dBytes.At outPtr)),
        chp_sep_pull2 (A := Eq (dBytes.At outPtr)),
        chp_sep_pull3 (A := Eq (dBytes.At outPtr)),
        chp_sep_push4 (A := Eq (dBytes.At outPtr))] at hMc4
    exact hMc4
  refine ⟨_, c6, pfxR, rHi, rLo, calW2, tailF',
    (((((((hB1.trans hB2).trans (boot0Steps_one hS3)).trans hB4).trans (boot0Steps_one hS5)).trans
          hB6).trans hBRo).trans
      ((hBc1.trans hBMc1).trans ((hBc3.trans hBMc2).trans (hBEp.trans (boot0Steps_one hRet))))),
    hPc6, by rw [hLc6, hLc5, hLc4, hLc3, hLc2, hLc1, hL7, hL6, hL5, hL4, hL3, hL2, hL1],
    hDc6 ▸ hLayc5, hPfxEq, ⟨hOutAt, hSepOut⟩,
    by rw [hRc6, (hRc5 .sp).1, e5Sp, BitVec.add_assoc]; rfl,
    by rw [hRc6, calleeRegs_rf_eq hRc5 e5Cal, hS10c4, hS11c4]⟩

private theorem chp_blk_eq_helper (tail : List UInt8) (pos k : Nat)
    (hTailLen : tail.length = pos) {i : Nat} (_hi : i < pos + 1 + k) :
    (if i < pos then tail.getD i 0 else if i = pos then 0x80 else 0) =
      (tail ++ [0x80] ++ List.replicate k 0).getD i 0 := by
  by_cases h1 : i < pos
  · simp only [h1, ↓reduceIte, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (hTailLen.symm ▸ h1)]
  · by_cases h2 : i = pos
    · rw [h2]; simp only [Nat.lt_irrefl, ↓reduceIte, List.append_assoc,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hTailLen),
        hTailLen, Nat.sub_self, List.cons_append, List.getElem?_cons_zero, Option.getD_some]
    · have hGt : pos < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
      have hSub : i - tail.length = (i - pos - 1) + 1 := by
        rw [hTailLen, Nat.sub_add_cancel (Nat.sub_pos_of_lt hGt)]
      simp only [h1, h2, ↓reduceIte, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (hTailLen.symm ▸ Nat.le_of_lt hGt), List.cons_append,
        hSub, List.getElem?_cons_succ]
      rw [List.nil_append, ← List.getD_eq_getElem?_getD, list_replicate_getD_zero]

private theorem chp_nat_lt16_cases {j : Nat} (hj : j < 16) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
    j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by
  match j with
  | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl)) | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  | 8 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  | 9 =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  | 10 =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl))))))))))
  | 11 =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl)))))))))))
  | 12 =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl rfl))))))))))))
  | 13 =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl rfl)))))))))))))
  | 14 =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
  | 15 =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))))
  | _ + 16 => exact absurd hj (Nat.not_lt.mpr (Nat.le_add_left 16 _))

/-- Branch A (`pos < 112`, 1 final padded block): `0x6000_6eb6..0x6000_6ed6`. -/
private theorem sha512_finalize_branchA (env : MmioEnv 32)
    (spBase hasherPtr : BitVec 32) (stackW hdrW : Nat → BitVec 32)
    (blkF1 pad2F0 : Nat → UInt8) (tail payload : List UInt8)
    (w3 w2 w1 w0 : BitVec 32) (restTail : Mem 32 → Prop) (sZ : MmioState 32)
    (hLayout : Bao1xMmioMemLayout sZ.mach.data.dmem) (hLive : CombohashDoneLiveness env)
    (hPcZ : sZ.mach.pc = pc64 0x60006eb6#32) (hSpZ : sZ.mach.data.regs.get .sp = spBase + 64#32)
    (hS3Z : sZ.mach.data.regs.get .s3 = hasherPtr + 32#32)
    (hS4Z : sZ.mach.data.regs.get .s4 = w3) (hS6Z : sZ.mach.data.regs.get .s6 = w2)
    (hS7Z : sZ.mach.data.regs.get .s7 = w1) (hS8Z : sZ.mach.data.regs.get .s8 = hasherPtr)
    (hS9Z : sZ.mach.data.regs.get .s9 = w0) (hHdr6 : hdrW 6 = HW_COMBOHASH_BASE)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 304)
    (hHAl : hasherPtr.toNat % 4 = 0) (hHSram : InSramSpan hasherPtr 168)
    (hLt112 : payload.length % 128 < 112) (hTailLen : tail.length = payload.length % 128)
    (hBlkF1 : ∀ i < 128, blkF1 i = if i < payload.length % 128 then tail.getD i 0
        else if i = payload.length % 128 then 0x80 else 0)
    (hBitLen : Int.toBytes 4 w3.toInt ++ Int.toBytes 4 w2.toInt ++
        Int.toBytes 4 w1.toInt ++ Int.toBytes 4 w0.toInt = u128ToBytesBE (8 * payload.length))
    (hMZ : ((CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF1).asSep ⋆
      (CryptoRegionV2.word spBase 16 stackW).asSep ⋆
        (CryptoRegionV2.byte (spBase + 132#32) 128 pad2F0).asSep ⋆
      (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆ restTail) sZ.mach.data.dmem) :
    ∃ (k : Nat) (a3 : MmioState 32) (pfxA : List (MmioEvent 32))
      (sw12 calW' pad2HiW : Nat → BitVec 32) (blkOut : List UInt8),
      Boot0Steps env k sZ a3 ∧ a3.mach.pc = pc64 0x60006ed6#32 ∧ a3.mmioLog = pfxA ++ sZ.mmioLog ∧
      HasOrderedMmio pfxA (combohashBlockStreamWrites
        (tail ++ [0x80] ++ List.replicate (111 - payload.length % 128) 0 ++
            u128ToBytesBE (8 * payload.length))) ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfxA → a = COMBOHASH_SFR_FR) ∧
      MmioEvent.write COMBOHASH_SFR_OPT2 4#32 32 ∉ pfxA ∧
      blkOut.length = 128 ∧
      Bao1xMmioMemLayout a3.mach.data.dmem ∧ a3.mach.data.regs.get .sp = spBase + 64#32 ∧
      (∀ r ∈ rvCalleeSaved, a3.mach.data.regs.get r = sZ.mach.data.regs.get r) ∧
      ((CryptoRegionV2.word (spBase + 48#32) 4 calW').asSep ⋆
       (CryptoRegionV2.byte (spBase + 132#32) 64 pad2F0).asSep ⋆
       (CryptoRegionV2.word (spBase + 196#32) 16 pad2HiW).asSep ⋆
       (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
       ((CryptoRegionV2.word spBase 12 sw12).asSep ⋆ Eq (blkOut.At (hasherPtr + 32#32))) ⋆
       restTail) a3.mach.data.dmem := by
  have hT := chk_fin_2a; let pos := payload.length % 128
  have hHNw : hasherPtr.toNat + 32 ≤ 2 ^ 32 := chp_hdr_nw hHSram
  let rfZ := sZ.mach.data.regs
  let mHdr : CryptoMemV2 := ⟨.word hasherPtr 8 hdrW, .empty, .empty, .empty, .empty, .empty⟩
  let rZ := mkCryptoRegsV2 rfZ [(.s8, .ptr 0 hasherPtr 0#32)]
  have hAgZ : rZ.agrees mHdr rfZ := mkCryptoRegsV2_agrees mHdr rfZ _ fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, by rw [RVal.eval, BitVec.add_zero]; exact hS8Z, rfl⟩
  let restA0 := (CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF1).asSep ⋆
    (CryptoRegionV2.word spBase 16 stackW).asSep ⋆
      (CryptoRegionV2.byte (spBase + 132#32) 128 pad2F0).asSep ⋆ restTail
  obtain ⟨_, a1, hB1, hL1, ⟨hP1, hR1, _⟩, _, hLy1, hD1Fn, hEq1⟩ := symV2_ckpt_layout env
    [(0x60006eb6#32, 4, .LW .a0 ⟨.s8, .int64 24⟩)] (cs0 := ⟨0x60006eb6#32, rZ, mHdr⟩) hT.2.2.2.1
      (frame := restA0)
    (fun cs => (cs.pc, (cs.regs.get .a0).eval, (cs.regs.get .sp).eval, getCalleeRegs cs.regs))
    (0x60006eba#32, hdrW 6, rfZ.X2,
      ⟨rfZ.X8, rfZ.X9, rfZ.X18, rfZ.X19, rfZ.X20, rfZ.X21, rfZ.X22, rfZ.X23, hasherPtr + 0#32,
          rfZ.X25, rfZ.X26, rfZ.X27⟩)
    ⟨hPcZ, hAgZ, cryptoMemV2_mk1_matches ⟨hHAl, hHNw⟩ (by
      dsimp only [restA0]; simp only [Std.ExtHashMap.sep_assoc] at hMZ ⊢
      rw [chp_sep_pull4] at hMZ; exact hMZ)⟩
    ⟨chp_sram_shrink hHSram (by decide), trivial, trivial, trivial, trivial, trivial⟩ hLayout rfl
  simp only [Prod.mk.injEq] at hEq1; rcases hEq1 with ⟨e1P, e1A0, e1Sp, e1Cal⟩
  have hD1 : a1.mach.data.dmem = sZ.mach.data.dmem := hD1Fn (by decide)
  have hCal1 : rfCalleeRegs a1.mach.data.regs = rfCalleeRegs rfZ := by
    rw [calleeRegs_rf_eq hR1 e1Cal, BitVec.add_zero, ← hS8Z]; rfl
  have hBlk1Sp := byteRegionV2_split_at (hasherPtr + 32#32) 112 16 blkF1 (by decide)
  have hBlkHi0 : (CryptoRegionV2.byte (hasherPtr + 32#32 + BitVec.ofNat 32 112) 16 (fun i => blkF1
        (112 + i))).asSep =
      (CryptoRegionV2.word (hasherPtr + 144#32) 4 (fun _ => 0#32)).asSep := by
    rw [BitVec.add_assoc, show (32#32 : BitVec 32) + BitVec.ofNat 32 112 =
        144#32 by decide, word_zero_eq_byte_zero]
    exact byteRegionV2_congr _ 16 _ _ fun i hi => by
      have hGt : payload.length % 128 < 112 + i :=
        Nat.lt_of_lt_of_le hLt112 (Nat.le_add_right 112 i)
      rw [hBlkF1 (112 + i) (Nat.add_lt_add_left hi 112)]
      simp only [Nat.not_lt.mpr (Nat.le_of_lt hGt), Nat.ne_of_gt hGt, ↓reduceIte]
  let wLen : Nat → BitVec 32 := fun j => if j == 3 then w0 else if j == 2 then w1 else if j == 1
    then w2 else if j == 0 then w3 else 0#32
  let mLen0 : CryptoMemV2 := ⟨.word (hasherPtr + 144#32) 4 (fun _ => 0#32), .empty, .empty, .empty,
      .empty, .empty⟩
  let mLen1 : CryptoMemV2 := ⟨.word (hasherPtr + 144#32) 4 wLen, .empty, .empty, .empty, .empty,
      .empty⟩
  let rfa1 := a1.mach.data.regs
  let ra1 := mkCryptoRegsV2 rfa1 [(.s8, .ptr 0 (hasherPtr + 144#32) (-144#32)), (.s4, .val w3),
      (.s6, .val w2), (.s7, .val w1), (.s9, .val w0)]
  have hAga1 : ra1.agrees mLen0 rfa1 := mkCryptoRegsV2_agrees mLen0 rfa1 _ fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · refine ⟨Reg.noConfusion, ?_, rfl⟩
      dsimp only [RVal.eval, rfa1]
      rw [show a1.mach.data.regs.get .s8 = rfZ.X24 from congrArg CalleeRegs.s8 hCal1]
      change sZ.mach.data.regs.get .s8 = _; rw [hS8Z, BitVec.add_assoc]; simp
    · exact ⟨Reg.noConfusion, (congrArg CalleeRegs.s4 hCal1).trans hS4Z, trivial⟩
    · exact ⟨Reg.noConfusion, (congrArg CalleeRegs.s6 hCal1).trans hS6Z, trivial⟩
    · exact ⟨Reg.noConfusion, (congrArg CalleeRegs.s7 hCal1).trans hS7Z, trivial⟩
    · exact ⟨Reg.noConfusion, (congrArg CalleeRegs.s9 hCal1).trans hS9Z, trivial⟩
  let restA1 := (CryptoRegionV2.byte (hasherPtr + 32#32) 112 blkF1).asSep ⋆
    ((CryptoRegionV2.word spBase 16 stackW).asSep ⋆
        (CryptoRegionV2.byte (spBase + 132#32) 128 pad2F0).asSep ⋆
     (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆ restTail)
  obtain ⟨_, a2, hB2, hL2, ⟨hP2, hR2, hM2⟩, _, hLy2, _, hEq2⟩ := symV2_ckpt_layout env tr_fin_brA
    (cs0 := ⟨0x60006eba#32, ra1, mLen0⟩) hT.2.2.2.2 (frame := restA1)
    (fun cs => (cs.pc, cs.mem, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
          (cs.regs.get .a2).eval,
      (cs.regs.get .ra).eval, (cs.regs.get .sp).eval, getCalleeRegs cs.regs))
    (PC_SHA512_COMPRESS_BLOCKS, mLen1, rfa1.X10, 0#32 + rfa1.X19, 1#32, 0x60006ed6#32, rfa1.X2,
      ⟨rfa1.X8, rfa1.X9, rfa1.X18, rfa1.X19, w3, rfa1.X21, w2, w1, hasherPtr + 144#32 + (-144#32),
          w0, rfa1.X26, rfa1.X27⟩)
    ⟨hP1.trans (congrArg pc64 e1P), hAga1, cryptoMemV2_mk1_matches
      ⟨bv32_al_sram hHSram (by decide : 144 ≤ 168) hHAl (by decide),
          Nat.le_of_lt (bv32_nw_sram hHSram (by decide : 144 + 16 ≤ 168))⟩
      (by
        rw [hD1]; have h := hMZ; rw [show (128 : Nat) = 112 + 16 from rfl, hBlk1Sp, hBlkHi0] at h
        dsimp only [restA1]; simp only [Std.ExtHashMap.sep_assoc] at h ⊢
        rw [chp_sep_pull2] at h; exact h)⟩
    ⟨chSramSub hHSram (by decide : 144 + 16 ≤ 168), trivial, trivial, trivial, trivial,
        trivial⟩ hLy1 rfl
  simp only [Prod.mk.injEq] at hEq2; rcases hEq2 with ⟨e2P, e2M, e2A0, e2A1, e2A2, e2Ra, e2Sp,
      e2Cal⟩
  have hM2' := (cryptoMemV2_mk1_unmatch (e2M ▸ hM2)).2
  let blkA := tail ++ [0x80] ++ List.replicate (111 - pos) 0 ++ u128ToBytesBE (8 * payload.length)
  have hPos112 : pos + 1 + (111 - pos) = 112 := by
    rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt_succ hLt112)]
  have hLoLen : (tail ++ [0x80] ++ List.replicate (111 - pos) 0).length = 112 := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      hTailLen]; exact hPos112
  have hBlkALen : blkA.length = 128 := by
    dsimp only [blkA]; rw [List.length_append, hLoLen,
      show (u128ToBytesBE (8 * payload.length)).length = 16 from rfl]
  have hBlkAFull : (CryptoRegionV2.byte (hasherPtr + 32#32) 112 blkF1).asSep ⋆
      (CryptoRegionV2.word (hasherPtr + 144#32) 4 wLen).asSep =
        Eq (blkA.At (hasherPtr + 32#32)) := by
    have hHi : (CryptoRegionV2.word (hasherPtr + 144#32) 4 wLen).asSep =
        Eq ((u128ToBytesBE (8 * payload.length)).At (hasherPtr + 144#32)) := by
      rw [← hBitLen]; unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base
      simp only [show List.range 4 = [0, 1, 2, 3] by decide, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, wLen, List.append_assoc]; rfl
    have hLo : (CryptoRegionV2.byte (hasherPtr + 32#32) 112 blkF1).asSep =
        Eq ((tail ++ [0x80] ++ List.replicate (111 - pos) 0).At (hasherPtr + 32#32)) := by
      rw [← byteRegionV2_eq_list, hLoLen]; refine byteRegionV2_congr _ 112 blkF1 _ fun i hi => ?_
      rw [hBlkF1 i (Nat.lt_trans hi (by decide))]
      exact chp_blk_eq_helper tail pos (111 - pos) hTailLen (hPos112.symm ▸ hi)
    rw [hLo, hHi, show blkA = (tail ++ [0x80] ++ List.replicate (111 - pos) 0) ++
        u128ToBytesBE (8 * payload.length) from rfl,
      Mem.At_append_sep _ (u128ToBytesBE (8 * payload.length)) (hasherPtr + 32#32)
        (by rw [hLoLen, show (u128ToBytesBE (8 * payload.length)).length = 16 from rfl]; decide),
      hLoLen, BitVec.add_assoc]; rfl
  obtain ⟨_, a3, stackW1, pfxA, hBComp, hL3, hOrdA, hRdsA, hNoOA, hP3, hSp3, hCal3, hLy3, hM3⟩ :=
    bao1xBoot0_combohash_sha512_compress_blocks_reads env a2
      ((CryptoRegionV2.byte (spBase + 132#32) 128 pad2F0).asSep ⋆
          (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆ restTail)
      spBase (hasherPtr + 32#32) 0x60006ed6#32 1 stackW blkA hLy2 hLive
        (hP2.trans (congrArg pc64 e2P))
      (by rw [(hR2 .sp).1, e2Sp]; change a1.mach.data.regs.get .sp = _; rw [(hR1 .sp).1, e1Sp];
           exact hSpZ)
      (by rw [(hR2 .a0).1, e2A0]; change a1.mach.data.regs.get .a0 = _; rw [(hR1 .a0).1, e1A0,
           hHdr6])
      (by rw [(hR2 .a1).1, e2A1, BitVec.zero_add]; exact (congrArg CalleeRegs.s3 hCal1).trans hS3Z)
      ((hR2 .a2).1.trans e2A2) ((hR2 .ra).1.trans e2Ra) (by decide) (by decide) hSpAl
      (chp_sram_shrink hSpSram (by decide))
      (bv32_al_sram hHSram (by decide : 32 ≤ 168) hHAl (by decide))
      (bv32_nw_sram hHSram (by decide : 32 + 128 ≤ 168)) hBlkALen
      (by dsimp only [restA1] at hM2'
          rw [chp_sep_pull2, ← Std.ExtHashMap.sep_assoc, hBlkAFull] at hM2'
          simp only [Std.ExtHashMap.sep_assoc] at hM2' ⊢; rw [chp_sep_pull2] at hM2'; exact hM2')
  have hOrdS : HasOrderedMmio pfxA (combohashBlockStreamWrites
      (tail ++ [0x80] ++ List.replicate (111 - payload.length % 128) 0 ++
          u128ToBytesBE (8 * payload.length))) := by
    have h1 : HasOrderedMmio pfxA (combohashBlockStreamWrites blkA) := by
      rw [combohashBlockStreamWrites_1 blkA hBlkALen, ← combohashPrefixWrites_one blkA hBlkALen]
      exact hOrdA
    have hDef : blkA = tail ++ [0x80] ++ List.replicate (111 - payload.length % 128) 0 ++
      u128ToBytesBE (8 * payload.length) := rfl
    rw [hDef] at h1; exact h1
  have hCal2 : rfCalleeRegs a2.mach.data.regs = rfCalleeRegs rfZ := by
    rw [calleeRegs_rf_eq hR2 e2Cal, show hasherPtr + 144#32 + (-144#32) =
        hasherPtr by rw [BitVec.add_assoc]; simp, ← hS4Z, ← hS6Z, ← hS7Z, ← hS8Z, ← hS9Z]
    rw [show rfa1.X8 = rfZ.X8 from congrArg CalleeRegs.s0 hCal1,
      show rfa1.X9 = rfZ.X9 from congrArg CalleeRegs.s1 hCal1,
        show rfa1.X18 = rfZ.X18 from congrArg CalleeRegs.s2 hCal1,
      show rfa1.X19 = rfZ.X19 from congrArg CalleeRegs.s3 hCal1,
        show rfa1.X21 = rfZ.X21 from congrArg CalleeRegs.s5 hCal1,
      show rfa1.X26 = rfZ.X26 from congrArg CalleeRegs.s10 hCal1,
        show rfa1.X27 = rfZ.X27 from congrArg CalleeRegs.s11 hCal1]; rfl
  have hStSp := wordRegionV2_split_at spBase 12 4 stackW1 (by decide)
  rw [show BitVec.ofNat 32 (4 * 12) = 48#32 by decide] at hStSp
  have hP2Sp := byteRegionV2_split_at (spBase + 132#32) 64 64 pad2F0 (by decide)
  rw [BitVec.add_assoc, show (132#32 : BitVec 32) + BitVec.ofNat 32 64 = 196#32 by decide] at hP2Sp
  let pad2HiW : Nat → BitVec 32 := fun j => bytesU32LEAt
    ((List.range 64).map fun i => pad2F0 (64 + i)) (4 * j)
  refine ⟨_, a3, pfxA, stackW1, (fun i => stackW1 (12 + i)), pad2HiW, blkA,
    (hB1.trans hB2).trans hBComp, hP3, by rw [hL3, hL2, hL1], hOrdS, hRdsA, hNoOA, hBlkALen, hLy3,
    hSp3, fun r hr => (hCal3 r hr).trans (calleeRegs_to_forall hCal2 r hr), ?_⟩
  rw [show (16 : Nat) = 12 + 4 from rfl, hStSp, show (128 : Nat) = 64 + 64 from rfl, hP2Sp,
      byte_eq_word_bytesU32LEAt (spBase + 196#32) 16 (fun i => pad2F0 (64 + i))] at hM3
  simp only [Std.ExtHashMap.sep_assoc] at hM3 ⊢
  rw [chp_sep_pull2,
      chp_sep_push5 (A := (CryptoRegionV2.word spBase 12 stackW1).asSep),
      chp_sep_push5 (A := Eq (blkA.At (hasherPtr + 32#32)))] at hM3
  exact hM3

/-- Branch B (`pos ≥ 112`, 2 final padded blocks): `0x6000_6e1c..0x6000_6ed6`. -/
private theorem sha512_finalize_branchB (env : MmioEnv 32)
    (spBase hasherPtr : BitVec 32) (stackW hdrW : Nat → BitVec 32)
    (blkF1 pad2F0 : Nat → UInt8) (tail payload : List UInt8)
    (w3 w2 w1 w0 : BitVec 32) (restTail : Mem 32 → Prop) (sZ : MmioState 32)
    (hLayout : Bao1xMmioMemLayout sZ.mach.data.dmem) (hLive : CombohashDoneLiveness env)
    (hPcZ : sZ.mach.pc = pc64 0x60006e1c#32) (hSpZ : sZ.mach.data.regs.get .sp = spBase + 64#32)
    (hS3Z : sZ.mach.data.regs.get .s3 = hasherPtr + 32#32)
    (hS4Z : sZ.mach.data.regs.get .s4 = w3) (hS6Z : sZ.mach.data.regs.get .s6 = w2)
    (hS7Z : sZ.mach.data.regs.get .s7 = w1) (hS8Z : sZ.mach.data.regs.get .s8 = hasherPtr)
    (hS9Z : sZ.mach.data.regs.get .s9 = w0) (hHdr6 : hdrW 6 = HW_COMBOHASH_BASE)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 304)
    (hHAl : hasherPtr.toNat % 4 = 0) (hHSram : InSramSpan hasherPtr 168)
    (_hGe112 : ¬(payload.length % 128 < 112)) (hTailLen : tail.length = payload.length % 128)
    (hBlkF1 : ∀ i < 128, blkF1 i = if i < payload.length % 128 then tail.getD i 0
        else if i = payload.length % 128 then 0x80 else 0)
    (hBitLen : Int.toBytes 4 w3.toInt ++ Int.toBytes 4 w2.toInt ++
        Int.toBytes 4 w1.toInt ++ Int.toBytes 4 w0.toInt = u128ToBytesBE (8 * payload.length))
    (hMZ : ((CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF1).asSep ⋆
      (CryptoRegionV2.word spBase 16 stackW).asSep ⋆
        (CryptoRegionV2.byte (spBase + 132#32) 128 pad2F0).asSep ⋆
      (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆ restTail) sZ.mach.data.dmem) :
    ∃ (k : Nat) (b6 : MmioState 32) (pfxB : List (MmioEvent 32))
      (sw12 calW' pad2HiW' : Nat → BitVec 32) (pad2LoF' : Nat → UInt8) (blkOut : List UInt8),
      Boot0Steps env k sZ b6 ∧ b6.mach.pc = pc64 0x60006ed6#32 ∧ b6.mmioLog = pfxB ++ sZ.mmioLog ∧
      HasOrderedMmio pfxB (combohashBlockStreamWrites
        ((tail ++ [0x80] ++ List.replicate (127 - payload.length % 128) 0) ++
         (List.replicate 112 0 ++ u128ToBytesBE (8 * payload.length)))) ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfxB → a = COMBOHASH_SFR_FR) ∧
      MmioEvent.write COMBOHASH_SFR_OPT2 4#32 32 ∉ pfxB ∧
      blkOut.length = 128 ∧
      Bao1xMmioMemLayout b6.mach.data.dmem ∧ b6.mach.data.regs.get .sp = spBase + 64#32 ∧
      b6.mach.data.regs.get .s2 = sZ.mach.data.regs.get .s2 ∧
      b6.mach.data.regs.get .s8 = sZ.mach.data.regs.get .s8 ∧
      b6.mach.data.regs.get .s10 = sZ.mach.data.regs.get .s10 ∧
      b6.mach.data.regs.get .s11 = sZ.mach.data.regs.get .s11 ∧
      ((CryptoRegionV2.word (spBase + 48#32) 4 calW').asSep ⋆
       (CryptoRegionV2.byte (spBase + 132#32) 64 pad2LoF').asSep ⋆
       (CryptoRegionV2.word (spBase + 196#32) 16 pad2HiW').asSep ⋆
       (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
       ((CryptoRegionV2.word spBase 12 sw12).asSep ⋆ Eq (blkOut.At (hasherPtr + 32#32))) ⋆
       restTail) b6.mach.data.dmem := by
  have hT := chk_fin_2a; have hSb := chk_fin_2b; have hCM := chp_rvCal_mem
  let pos := payload.length % 128
  have hPosLt : pos < 128 := Nat.mod_lt _ (by decide)
  have hHNw : hasherPtr.toNat + 32 ≤ 2 ^ 32 := chp_hdr_nw hHSram
  let rfZ := sZ.mach.data.regs
  let mHdr : CryptoMemV2 := ⟨.word hasherPtr 8 hdrW, .empty, .empty, .empty, .empty, .empty⟩
  let rZ := mkCryptoRegsV2 rfZ [(.s8, .ptr 0 hasherPtr 0#32)]
  have hAgZ : rZ.agrees mHdr rfZ := mkCryptoRegsV2_agrees mHdr rfZ _ fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, by rw [RVal.eval, BitVec.add_zero]; exact hS8Z, rfl⟩
  let restB0 := (CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF1).asSep ⋆
    (CryptoRegionV2.word spBase 16 stackW).asSep ⋆
      (CryptoRegionV2.byte (spBase + 132#32) 128 pad2F0).asSep ⋆ restTail
  obtain ⟨_, b1, hB1, hL1, ⟨hP1, hR1, _⟩, _, hLy1, hD1Fn, hEq1⟩ := symV2_ckpt_layout env tr_fin_brB1
    (cs0 := ⟨0x60006e1c#32, rZ, mHdr⟩) hT.1 (frame := restB0)
    (fun cs => (cs.pc, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval, (cs.regs.get .a2).eval,
      (cs.regs.get .ra).eval, (cs.regs.get .sp).eval, getCalleeRegs cs.regs))
    (PC_SHA512_COMPRESS_BLOCKS, 0#32 + hdrW 6, 0#32 + rfZ.X19, 1#32, 0x60006e2e#32, rfZ.X2,
      ⟨rfZ.X8, rfZ.X9, rfZ.X18, rfZ.X19, rfZ.X20, hdrW 6, rfZ.X22, rfZ.X23, hasherPtr + 0#32,
          rfZ.X25, rfZ.X26, rfZ.X27⟩)
    ⟨hPcZ, hAgZ, cryptoMemV2_mk1_matches ⟨hHAl, hHNw⟩ (by
      dsimp only [restB0]; simp only [Std.ExtHashMap.sep_assoc] at hMZ ⊢
      rw [chp_sep_pull4] at hMZ; exact hMZ)⟩
    ⟨chp_sram_shrink hHSram (by decide), trivial, trivial, trivial, trivial, trivial⟩ hLayout rfl
  simp only [Prod.mk.injEq] at hEq1; rcases hEq1 with ⟨e1P, e1A0, e1A1, e1A2, e1Ra, e1Sp, e1Cal⟩
  have hD1 : b1.mach.data.dmem = sZ.mach.data.dmem := hD1Fn (by decide)
  have hCal1 := calleeRegs_rf_eq hR1 e1Cal
  let blkB1 := tail ++ [0x80] ++ List.replicate (127 - pos) 0
  have hPos128 : pos + 1 + (127 - pos) = 128 := by
    rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt_succ hPosLt)]
  have hBlkB1Len : blkB1.length = 128 := by
    simp only [blkB1, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      hTailLen]; exact hPos128
  have hBlkB1Eq : (CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF1).asSep = Eq
    (blkB1.At (hasherPtr + 32#32)) := by
    rw [← byteRegionV2_eq_list, hBlkB1Len]; refine byteRegionV2_congr _ 128 blkF1 _ fun i hi => ?_
    rw [hBlkF1 i hi]
    exact chp_blk_eq_helper tail pos (127 - pos) hTailLen (hPos128.symm ▸ hi)
  obtain ⟨_, b2, stackW1, pfxB1, hBComp1, hL2, hOrdB1, hRdsB1, hNoOB1, hP2, hSp2, hCal2, hLy2,
      hM2⟩ :=
    bao1xBoot0_combohash_sha512_compress_blocks_reads env b1
      ((CryptoRegionV2.byte (spBase + 132#32) 128 pad2F0).asSep ⋆
          (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆ restTail)
      spBase (hasherPtr + 32#32) 0x60006e2e#32 1 stackW blkB1 hLy1 hLive
        (hP1.trans (congrArg pc64 e1P))
      ((hR1 .sp).1.trans (e1Sp.trans hSpZ)) (by rw [(hR1 .a0).1, e1A0, BitVec.zero_add, hHdr6])
      (by rw [(hR1 .a1).1, e1A1, BitVec.zero_add]; exact hS3Z) ((hR1 .a2).1.trans e1A2)
        ((hR1 .ra).1.trans e1Ra)
      (by decide) (by decide) hSpAl (chp_sram_shrink hSpSram (by decide))
      (bv32_al_sram hHSram (by decide : 32 ≤ 168) hHAl (by decide))
      (bv32_nw_sram hHSram (by decide : 32 + 128 ≤ 168)) hBlkB1Len
      (by rw [hD1]; have h := hMZ; rw [hBlkB1Eq] at h
          simp only [Std.ExtHashMap.sep_assoc] at h ⊢; rw [chp_sep_pull2] at h; exact h)
  -- `memset(spBase + 132, 0, 112)`
  let rfb2 := b2.mach.data.regs
  obtain ⟨b3, hB3, hL3, hP3, hD3, h3A0, h3A1, h3A2, _, _, _, _, _, _, h3Ra, h3Sp, h3Cal⟩ :=
    mc_alu_seg env tr_fin_brB2 hT.2.1 hP2 PC_MEMSET (rfb2.X2 + 68#32) 0#32 112#32 rfb2.X13 rfb2.X14
      rfb2.X16
      rfb2.X17 rfb2.X31 rfb2.X8 0x60006e3e#32 rfb2.X2 (rfCalleeRegs rfb2) rfl
  have hP2Sp := byteRegionV2_split_at (spBase + 132#32) 112 16 pad2F0 (by decide)
  rw [BitVec.add_assoc, show (132#32 : BitVec 32) + BitVec.ofNat 32 112 = 244#32 by decide] at hP2Sp
  let bRest := (CryptoRegionV2.word spBase 16 stackW1).asSep ⋆ Eq (blkB1.At (hasherPtr + 32#32)) ⋆
    (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆ restTail
  obtain ⟨_, b4, hBMs3, hL4, hP4, _, hSp4, hCal4, hLy4, hM4⟩ :=
    bao1xBoot0_memset_zero_bytes_correct env b3
      ((CryptoRegionV2.byte (spBase + 244#32) 16 (fun i => pad2F0 (112 + i))).asSep ⋆ bRest)
      (spBase + 132#32) 0x60006e3e#32 112 pad2F0 (hD3 ▸ hLy2) hP3
      (by rw [h3A0]; change b2.mach.data.regs.get .sp + 68#32 = _; rw [hSp2, BitVec.add_assoc]; rfl)
      h3A1 h3A2 h3Ra (by decide) (chSramSub hSpSram (by decide : 132 + 112 ≤ 304))
      (by rw [hD3]; have h := hM2; rw [show (128 : Nat) = 112 + 16 from rfl, hP2Sp] at h
          dsimp only [bRest]; simp only [Std.ExtHashMap.sep_assoc] at h ⊢
          rw [chp_sep_pull3,
            chp_sep_pull3 (A := (CryptoRegionV2.word spBase 16 stackW1).asSep)] at h
          exact h)
  have hCalB4 : rfCalleeRegs b4.mach.data.regs = rfCalleeRegs b1.mach.data.regs :=
    rfCalleeRegs_of_forall fun r hr => (hCal4 r hr).trans
      ((calleeRegs_to_forall h3Cal r hr).trans (hCal2 r hr))
  have hSp4' : b4.mach.data.regs.get .sp = spBase + 64#32 := hSp4.trans (h3Sp.trans hSp2)
  -- `tr_fin_sb16` (ALL 28 instructions in ONE `rfl`!)
  let rfb4 := b4.mach.data.regs
  let b8of (w : BitVec 32) (s : Nat) : UInt8 := UInt8.ofBitVec ((w >>> s).setWidth 8)
  let f16 : Nat → UInt8 := fun j =>
    if j == 3 then b8of w3 24 else if j == 2 then b8of w3 16 else if j == 1 then b8of w3 8 else
    if j == 0 then UInt8.ofBitVec (w3.setWidth 8) else if j == 7 then b8of w2 24 else
    if j == 6 then b8of w2 16 else if j == 5 then b8of w2 8 else
    if j == 4 then UInt8.ofBitVec (w2.setWidth 8) else if j == 11 then b8of w1 24 else
    if j == 10 then b8of w1 16 else if j == 9 then b8of w1 8 else
    if j == 8 then UInt8.ofBitVec (w1.setWidth 8) else if j == 15 then b8of w0 24 else
    if j == 14 then b8of w0 16 else if j == 13 then b8of w0 8 else
    if j == 12 then UInt8.ofBitVec (w0.setWidth 8) else pad2F0 (112 + j)
  let m16_0 : CryptoMemV2 :=
    ⟨.byte (spBase + 244#32) 16 (fun i => pad2F0 (112 + i)), .empty, .empty, .empty, .empty, .empty⟩
  let m16_1 : CryptoMemV2 :=
    ⟨.byte (spBase + 244#32) 16 f16, .empty, .empty, .empty, .empty, .empty⟩
  let rb4 := mkCryptoRegsV2 rfb4 [(.sp, .ptr 0 (spBase + 244#32) (-180#32)), (.s4, .val w3),
    (.s6, .val w2), (.s7, .val w1), (.s9, .val w0)]
  have hAgb4 : rb4.agrees m16_0 rfb4 := mkCryptoRegsV2_agrees m16_0 rfb4 _ fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · refine ⟨Reg.noConfusion, ?_, rfl⟩
      dsimp only [RVal.eval, rfb4]; rw [hSp4', BitVec.add_assoc]; rfl
    · exact ⟨Reg.noConfusion, (congrArg CalleeRegs.s4 (hCalB4.trans hCal1)).trans hS4Z, trivial⟩
    · exact ⟨Reg.noConfusion, (congrArg CalleeRegs.s6 (hCalB4.trans hCal1)).trans hS6Z, trivial⟩
    · exact ⟨Reg.noConfusion, (congrArg CalleeRegs.s7 (hCalB4.trans hCal1)).trans hS7Z, trivial⟩
    · exact ⟨Reg.noConfusion, (congrArg CalleeRegs.s9 (hCalB4.trans hCal1)).trans hS9Z, trivial⟩
  obtain ⟨_, b5, hB5, hL5, ⟨hP5, hR5, hM5⟩, _, hLy5, _, hEq5⟩ := symV2_ckpt_layout env tr_fin_sb16
    (cs0 := ⟨0x60006e3e#32, rb4, m16_0⟩) hSb
    (frame := (CryptoRegionV2.byte (spBase + 132#32) 112 (fun _ => 0)).asSep ⋆ bRest)
    (fun cs => (cs.pc, cs.mem, (cs.regs.get .sp).eval, (cs.regs.get .s2).eval,
      (cs.regs.get .s5).eval, (cs.regs.get .s8).eval, (cs.regs.get .s10).eval,
      (cs.regs.get .s11).eval))
    (0x60006eae#32, m16_1, spBase + 244#32 + (-180#32), rfb4.X18, rfb4.X21, rfb4.X24, rfb4.X26,
      rfb4.X27)
    ⟨hP4, hAgb4, cryptoMemV2_mk1_matches
      (Nat.le_of_lt (bv32_nw_sram hSpSram (by decide : 244 + 16 ≤ 304))) (chp_sep_pull2 ▸ hM4)⟩
    ⟨chSramSub hSpSram (by decide : 244 + 16 ≤ 304), trivial, trivial, trivial, trivial,
      trivial⟩ hLy4 rfl
  simp only [Prod.mk.injEq] at hEq5
  rcases hEq5 with ⟨e5P, e5M, e5Sp, e5S2, e5S5, e5S8, e5S10, e5S11⟩
  have hM5' := (cryptoMemV2_mk1_unmatch (e5M ▸ hM5)).2
  let blkB2 := List.replicate 112 (0 : UInt8) ++ u128ToBytesBE (8 * payload.length)
  have hBlkB2Len : blkB2.length = 128 := by
    simp [blkB2, show (u128ToBytesBE (8 * payload.length)).length = 16 from rfl]
  have hBlkB2Eq : (CryptoRegionV2.byte (spBase + 132#32) 112 (fun _ => 0)).asSep ⋆
      (CryptoRegionV2.byte (spBase + 244#32) 16 f16).asSep = Eq (blkB2.At (spBase + 132#32)) := by
    have hZ : (CryptoRegionV2.byte (spBase + 132#32) 112 (fun _ => 0)).asSep =
        Eq ((List.replicate 112 (0 : UInt8)).At (spBase + 132#32)) := by
      rw [← byteRegionV2_eq_list, List.length_replicate]
      exact byteRegionV2_congr _ 112 _ _ fun i _ => (list_replicate_getD_zero 112 i).symm
    have hL : (CryptoRegionV2.byte (spBase + 244#32) 16 f16).asSep =
        Eq ((u128ToBytesBE (8 * payload.length)).At (spBase + 244#32)) := by
      rw [← hBitLen, ← byteRegionV2_eq_list, show (Int.toBytes 4 w3.toInt ++ Int.toBytes 4 w2.toInt
        ++ Int.toBytes 4 w1.toInt ++ Int.toBytes 4 w0.toInt).length = 16 by
        simp [Int.toBytes_length]]
      refine byteRegionV2_congr _ 16 f16 _ fun j hj => ?_
      rw [int_toBytes4_eq_u32 w3, int_toBytes4_eq_u32 w2, int_toBytes4_eq_u32 w1,
        int_toBytes4_eq_u32 w0]
      rcases chp_nat_lt16_cases hj with
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [f16, b8of]
    rw [hZ, hL, show blkB2 = List.replicate 112 (0 : UInt8) ++
        u128ToBytesBE (8 * payload.length) from rfl, Mem.At_append_sep _ _ (spBase + 132#32)
        (by rw [List.length_replicate, show (u128ToBytesBE (8 * payload.length)).length = 16 from
          rfl]; decide), List.length_replicate, BitVec.add_assoc]; rfl
  -- Compress block 2 (`0x60006eae..0x60006ed6`)
  let rfb5 := b5.mach.data.regs
  obtain ⟨b5', hB5', hL5', hP5', hD5', h5'A0, h5'A1, h5'A2, _, _, _, _, _, _, h5'Ra, h5'Sp, h5C⟩ :=
    mc_alu_seg env tr_fin_brB3 hT.2.2.1 (hP5.trans (congrArg pc64 e5P)) PC_SHA512_COMPRESS_BLOCKS
      (0#32 + rfb5.X21) (rfb5.X2 + 68#32) 1#32 rfb5.X13 rfb5.X14 rfb5.X16 rfb5.X17 rfb5.X31 rfb5.X8
      0x60006ed6#32 rfb5.X2 (rfCalleeRegs rfb5) rfl
  have hSp5' : b5.mach.data.regs.get .sp = spBase + 64#32 := by
    rw [(hR5 .sp).1, e5Sp, BitVec.add_assoc]; rfl
  obtain ⟨_, b6, stackW2, pfxB2, hBComp2, hL6, hOrdB2, hRdsB2, hNoOB2, hP6, hSp6, hCal6, hLy6,
      hM6⟩ :=
    bao1xBoot0_combohash_sha512_compress_blocks_reads env b5'
      (Eq (blkB1.At (hasherPtr + 32#32)) ⋆ (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆ restTail)
      spBase (spBase + 132#32) 0x60006ed6#32 1 stackW1 blkB2 (hD5' ▸ hLy5) hLive hP5'
      (by rw [h5'Sp]; exact hSp5')
      (by
        rw [h5'A0, BitVec.zero_add]; change b5.mach.data.regs.get .s5 = _; rw [(hR5 .s5).1, e5S5]
        exact (congrArg CalleeRegs.s5 (hCalB4.trans hCal1)).trans hHdr6)
      (by
        rw [h5'A1]; change b5.mach.data.regs.get .sp + 68#32 = _
        rw [hSp5', BitVec.add_assoc]; rfl)
      h5'A2 h5'Ra (by decide) (by decide) hSpAl (chp_sram_shrink hSpSram (by decide))
      (bv32_al_sram hSpSram (by decide : 132 ≤ 304) hSpAl (by decide))
      (bv32_nw_sram hSpSram (by decide : 132 + 128 ≤ 304)) hBlkB2Len
      (by rw [hD5']
          rw [chp_sep_pull2, ← Std.ExtHashMap.sep_assoc, hBlkB2Eq] at hM5'
          dsimp only [bRest] at hM5'; simp only [Std.ExtHashMap.sep_assoc] at hM5' ⊢
          rw [chp_sep_pull2] at hM5'; exact hM5')
  have hOrdS : HasOrderedMmio (pfxB2 ++ pfxB1) (combohashBlockStreamWrites
      ((tail ++ [0x80] ++ List.replicate (127 - payload.length % 128) 0) ++
       (List.replicate 112 0 ++ u128ToBytesBE (8 * payload.length)))) := by
    have h12 : HasOrderedMmio (pfxB2 ++ pfxB1) (combohashBlockStreamWrites (blkB1 ++ blkB2)) := by
      rw [combohashBlockStreamWrites_2 blkB1 blkB2 hBlkB1Len hBlkB2Len,
        ← combohashPrefixWrites_one blkB1 hBlkB1Len, ← combohashPrefixWrites_one blkB2 hBlkB2Len]
      exact hasOrderedMmio_join hOrdB1 hOrdB2
    exact h12
  have hStSp := wordRegionV2_split_at spBase 12 4 stackW2 (by decide)
  rw [show BitVec.ofNat 32 (4 * 12) = 48#32 by decide] at hStSp
  let pad2LoF' : Nat → UInt8 := fun i => blkB2.getD i 0
  let pad2HiW' : Nat → BitVec 32 := fun j => bytesU32LEAt (blkB2.drop 64) (4 * j)
  have hB2Sp : Eq (blkB2.At (spBase + 132#32)) =
      (CryptoRegionV2.byte (spBase + 132#32) 64 pad2LoF').asSep ⋆
      (CryptoRegionV2.word (spBase + 196#32) 16 pad2HiW').asSep := by
    have hLo : (CryptoRegionV2.byte (spBase + 132#32) 64 pad2LoF').asSep =
        Eq ((blkB2.take 64).At (spBase + 132#32)) := by
      rw [← byteRegionV2_eq_list, List.length_take, hBlkB2Len, show min 64 128 = 64 by decide]
      exact byteRegionV2_congr _ 64 pad2LoF' _ fun i hi => by
        simp [pad2LoF', List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
    rw [hLo, wordRegionV2_bytesU32LEAt (spBase + 196#32) 16 (blkB2.drop 64)
      (by rw [List.length_drop, hBlkB2Len])]
    conv => lhs; rw [← List.take_append_drop 64 blkB2]
    rw [Mem.At_append_sep _ _ (spBase + 132#32)
      (by rw [List.length_take, List.length_drop, hBlkB2Len]; decide),
      List.length_take, hBlkB2Len, show min 64 128 = 64 by decide, BitVec.add_assoc]; rfl
  refine ⟨_, b6, pfxB2 ++ pfxB1, stackW2, (fun i => stackW2 (12 + i)), pad2HiW', pad2LoF', blkB1,
    ((((hB1.trans hBComp1).trans (hB3.trans hBMs3)).trans hB5).trans hB5').trans hBComp2,
    hP6, by rw [hL6, hL5', hL5, hL4, hL3, hL2, hL1, List.append_assoc], hOrdS,
    (fun a v w hm => by rw [List.mem_append] at hm; exact hm.elim (hRdsB2 a v w) (hRdsB1 a v w)),
    (fun hm => by rw [List.mem_append] at hm; exact hm.elim hNoOB2 hNoOB1),
    hBlkB1Len, hLy6, hSp6,
    by rw [hCal6 .s2 hCM.1, show b5'.mach.data.regs.get .s2 = rfb5.X18 from
         congrArg CalleeRegs.s2 h5C]; change b5.mach.data.regs.get .s2 = _
       rw [(hR5 .s2).1, e5S2]; exact congrArg CalleeRegs.s2 (hCalB4.trans hCal1),
    by rw [hCal6 .s8 hCM.2.2.1, show b5'.mach.data.regs.get .s8 = rfb5.X24 from
         congrArg CalleeRegs.s8 h5C]; change b5.mach.data.regs.get .s8 = _
       rw [(hR5 .s8).1, e5S8]
       exact (congrArg CalleeRegs.s8 (hCalB4.trans hCal1)).trans (by rw [BitVec.add_zero, hS8Z]),
    by rw [hCal6 .s10 hCM.2.2.2.1, show b5'.mach.data.regs.get .s10 = rfb5.X26 from
         congrArg CalleeRegs.s10 h5C]; change b5.mach.data.regs.get .s10 = _
       rw [(hR5 .s10).1, e5S10]; exact congrArg CalleeRegs.s10 (hCalB4.trans hCal1),
    by rw [hCal6 .s11 hCM.2.2.2.2, show b5'.mach.data.regs.get .s11 = rfb5.X27 from
         congrArg CalleeRegs.s11 h5C]; change b5.mach.data.regs.get .s11 = _
       rw [(hR5 .s11).1, e5S11]; exact congrArg CalleeRegs.s11 (hCalB4.trans hCal1), ?_⟩
  rw [show (16 : Nat) = 12 + 4 from rfl, hStSp, hB2Sp] at hM6
  simp only [Std.ExtHashMap.sep_assoc] at hM6 ⊢
  rw [chp_sep_pull2,
      chp_sep_push5 (A := (CryptoRegionV2.word spBase 12 stackW2).asSep),
      chp_sep_push3 (A := Eq (blkB1.At (hasherPtr + 32#32)))] at hM6
  exact hM6

/-- Conditional `memset` zero-pad (`pos < 127`) + `ANDI 112 / BNE` branch (`0x6000_6dfe..6e18`). -/
private theorem sha512_finalize_zero_pad (env : MmioEnv 32)
    (spBase hasherPtr : BitVec 32) (pos : Nat) (blkF1 : Nat → UInt8) (rest : Mem 32 → Prop)
    (s8 : MmioState 32) (hPosLt : pos < 128) (hHSram : InSramSpan hasherPtr 168)
    (hLay8 : Bao1xMmioMemLayout s8.mach.data.dmem)
    (hP8 : s8.mach.pc = pc64 (if pos = 127 then 0x60006e1c#32 else 0x60006dfe#32))
    (hSp8 : s8.mach.data.regs.get .sp = spBase + 64#32)
    (hS5_8 : s8.mach.data.regs.get .s5 = BitVec.ofNat 32 pos)
    (hT38 : s8.mach.data.regs.get .t3 = hasherPtr + 32#32 + BitVec.ofNat 32 pos)
    (hBlkZero : ∀ i, pos < i → i < 128 → blkF1 i = 0)
    (hM8 : ((CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF1).asSep ⋆ rest) s8.mach.data.dmem) :
    ∃ kZ sZ, Boot0Steps env kZ s8 sZ ∧
      sZ.mach.pc = pc64 (if pos < 112 then 0x60006eb6#32 else 0x60006e1c#32) ∧
      sZ.mmioLog = s8.mmioLog ∧ Bao1xMmioMemLayout sZ.mach.data.dmem ∧
      ((CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF1).asSep ⋆ rest) sZ.mach.data.dmem ∧
      sZ.mach.data.regs.get .sp = spBase + 64#32 ∧
      rfCalleeRegs sZ.mach.data.regs = rfCalleeRegs s8.mach.data.regs := by
  have hT1c := chk_fin_1c; have hBr := chk_fin_br
  by_cases h127 : pos = 127
  · simp only [h127, ↓reduceIte] at hP8
    exact ⟨0, s8, .refl _, by simp only [h127, show ¬ (127 < 112) by decide, ↓reduceIte]; exact hP8,
      rfl, hLay8, hM8, hSp8, rfl⟩
  · simp only [h127, ↓reduceIte] at hP8; let rf8 := s8.mach.data.regs
    obtain ⟨_, z1, hBz1, hLz1, hPz1, hRz1, hDz1, hEqz1⟩ :=
      symV2_alu_ckpt env tr_fin_ms2 hT1c.2.2.1
        (fun cs => (cs.pc, cs.mem, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
          (cs.regs.get .a2).eval, (cs.regs.get .ra).eval, (cs.regs.get .sp).eval,
          getCalleeRegs cs.regs))
        (PC_MEMSET, mEmpty, rf8.X28 + 1#32, 0#32, rf8.X21 ^^^ 127#32, 0x60006e10#32, rf8.X2,
          rfCalleeRegs rf8) hP8 rfl
    simp only [Prod.mk.injEq] at hEqz1
    rcases hEqz1 with ⟨ezP, ezM, ezA0, ezA1, ezA2, ezRa, ezSp, ezCal⟩
    have hDz1' := hDz1 ezM
    have hPos128 : pos + 1 + (127 - pos) = 128 := by
      rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt_succ hPosLt)]
    have hBlkSp := byteRegionV2_split_at (hasherPtr + 32#32) (pos + 1) (127 - pos) blkF1
      (hPos128.symm ▸ by decide)
    rw [hPos128] at hBlkSp
    let zRest := (CryptoRegionV2.byte (hasherPtr + 32#32) (pos + 1) blkF1).asSep ⋆ rest
    obtain ⟨_, z2, hBMs2, hLz2, hPz2, _, hSpz2, hCalz2, hLyz2, hMz2⟩ :=
      bao1xBoot0_memset_zero_bytes_correct env z1 zRest
        (hasherPtr + 32#32 + BitVec.ofNat 32 (pos + 1)) 0x60006e10#32 (127 - pos)
        (fun i => blkF1 (pos + 1 + i)) (hDz1' ▸ hLay8) (hPz1.trans (congrArg pc64 ezP))
        (by
          rw [(hRz1 .a0).1, ezA0]; change s8.mach.data.regs.get .t3 + 1#32 = _
          rw [hT38, BitVec.add_assoc, show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
            ← BitVec.ofNat_add])
        ((hRz1 .a1).1.trans ezA1)
        (by
          rw [(hRz1 .a2).1, ezA2]; change s8.mach.data.regs.get .s5 ^^^ 127#32 = _
          rw [hS5_8]; exact bv32_xor_127 pos hPosLt)
        ((hRz1 .ra).1.trans ezRa) (by decide)
        (by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact chSramSub hHSram (by rw [Nat.add_assoc, hPos128]; decide))
        (by rw [hDz1']; have h := hM8; rw [hBlkSp] at h; dsimp only [zRest]
            rw [Std.ExtHashMap.sep_assoc, chp_sep_pull2] at h; exact h)
    have hMz2Re : ((CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF1).asSep ⋆
        rest) z2.mach.data.dmem := by
      rw [byteRegionV2_congr _ (127 - pos) (fun _ => 0) (fun i => blkF1 (pos + 1 + i))
        (fun i hi => (hBlkZero (pos + 1 + i) (Nat.lt_of_lt_of_le (Nat.lt_succ_self pos)
          (Nat.le_add_right _ _)) (hPos128 ▸ Nat.add_lt_add_left hi (pos + 1))).symm)] at hMz2
      dsimp only [zRest] at hMz2
      rw [chp_sep_pull2, ← Std.ExtHashMap.sep_assoc, ← hBlkSp] at hMz2; exact hMz2
    let rfz2 := z2.mach.data.regs
    obtain ⟨z3, hBz3, hLz3, hPz3, hDz3, h3A0, h3A1, _, _, _, _, _, _, _, _, h3Sp, h3Cal⟩ :=
      mc_alu_seg env
        [(0x60006e10#32, 4, .ANDI .a0 .s5 (.int64 112)),
         (0x60006e14#32, 4, .ADDI .a1 .x0 (.int64 112))]
        hT1c.2.2.2 hPz2 0x60006e18#32 (rfz2.X21 &&& 112#32) 112#32 rfz2.X12 rfz2.X13 rfz2.X14
        rfz2.X16 rfz2.X17 rfz2.X31 rfz2.X8 rfz2.X1 rfz2.X2 (rfCalleeRegs rfz2) rfl
    obtain ⟨z4, hSz4, hPz4, hRz4, hDz4, hLz4⟩ :=
      boot0Step_br_ex (env := env) .bne hPz3 hBr.2.1 (fun _ => by decide)
    have hCalz2' : rfCalleeRegs z2.mach.data.regs = rfCalleeRegs rf8 :=
      rfCalleeRegs_of_forall fun r hr =>
        (hCalz2 r hr).trans (calleeRegs_to_forall (calleeRegs_rf_eq hRz1 ezCal) r hr)
    have hAnd112 : BrKind.bne.eval (z3.mach.data.regs.get .a0) (z3.mach.data.regs.get .a1) =
        decide (pos < 112) := by
      rw [h3A0, h3A1]; unfold BrKind.eval
      change (!(z2.mach.data.regs.get .s5 &&& 112#32 == 112#32)) = decide (pos < 112)
      rw [show z2.mach.data.regs.get .s5 = BitVec.ofNat 32 pos from
            (congrArg CalleeRegs.s5 hCalz2').trans hS5_8, bv32_and_112_eq pos hPosLt]
      by_cases hlt : pos < 112
      · simp only [hlt, Nat.not_le.mpr hlt, decide_false, decide_true, Bool.not_false]
      · simp only [hlt, Nat.le_of_not_lt hlt, decide_true, decide_false, Bool.not_true]
    rw [show (if BrKind.bne.eval (z3.mach.data.regs.get .a0) (z3.mach.data.regs.get .a1) = true
          then 0x60006e18#32 + (158 : Int64).toBitVec.setWidth 32
          else 0x60006e18#32 + 4#32) =
        if pos < 112 then 0x60006eb6#32 else 0x60006e1c#32 by
      rw [hAnd112]; by_cases h : pos < 112 <;> simp [h] <;> decide] at hPz4
    exact ⟨_, z4, ((hBz1.trans hBMs2).trans hBz3).trans (boot0Steps_one hSz4), hPz4,
      by rw [hLz4, hLz3, hLz2, hLz1], hDz4 ▸ hDz3 ▸ hLyz2, hDz4 ▸ hDz3 ▸ hMz2Re,
      hRz4 ▸ h3Sp.trans (hSpz2.trans ((hRz1 .sp).1.trans (ezSp.trans hSp8))),
      hRz4 ▸ h3Cal.trans hCalz2'⟩

/-- Prologue + 53-insn bit-length + `0x80` + zero-pad (`0x6000_6d02..0x6000_6e1c/6eb6`),
parameterized by arbitrary Rust `#[repr(Rust)]` struct-padding bytes `pad1` (`28..31`, 4 B) and
`pad2` (`161..167`, 7 B), neither of which is read or written by `PC_SHA512_FINALIZE`. -/
private theorem sha512_finalize_prologue (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop) (spBase hasherPtr outPtr ra : BitVec 32)
    (stackW outW : Nat → BitVec 32) (payload pad1 pad2 : List UInt8)
    (hp1 : pad1.length = 4) (hp2 : pad2.length = 7)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hPc : st.mach.pc = pc64 PC_SHA512_FINALIZE)
    (hSp : st.mach.data.regs.get .sp = spBase + 304#32)
    (hA0 : st.mach.data.regs.get .a0 = outPtr) (hA1 : st.mach.data.regs.get .a1 = hasherPtr)
    (hRa : st.mach.data.regs.get .ra = ra) (hSpAl : spBase.toNat % 4 = 0)
      (hSpSram : InSramSpan spBase 304)
    (hHAl : hasherPtr.toNat % 4 = 0) (hHSram : InSramSpan hasherPtr 168)
    (hMem : ((CryptoRegionV2.word spBase 76 stackW).asSep ⋆
          Eq ((sha512HasherStateBytesWithPad payload pad1 pad2).At hasherPtr) ⋆
      (CryptoRegionV2.word outPtr 16 outW).asSep ⋆ frame) st.mach.data.dmem) :
    let blocks := payload.length / 128; let pos := payload.length % 128
    let tail := payload.drop (128 * blocks)
    let hdrW : Nat → BitVec 32 := fun i => match i with
      | 0 => HW_SEG_LKEY_MEM + 0x600#32 | 1 => 16#32
      | 2 => BitVec.ofNat 32 blocks | 3 => BitVec.ofNat 32 (blocks >>> 32)
      | 4 => BitVec.ofNat 32 (blocks >>> 64) | 5 => BitVec.ofNat 32 (blocks >>> 96)
      | 6 => HW_COMBOHASH_BASE | _ => bytesU32LEAt pad1 0
    let blkF1 : Nat → UInt8 := fun i => if i < pos then tail.getD i 0 else if i = pos then 0x80
      else 0
    let tailF0 : Nat → UInt8 := fun i => if i == 0 then UInt8.ofNat pos else pad2.getD (i - 1) 0
    let w0 := bswap32 ((hdrW 2 <<< 10) ||| (BitVec.ofNat 32 pos <<< 3))
    let w1 := bswap32 ((hdrW 3 <<< 10) ||| (hdrW 2 >>> 22))
    let w2 := bswap32 ((hdrW 4 <<< 10) ||| (hdrW 3 >>> 22))
    let w3 := bswap32 ((hdrW 5 <<< 10) ||| (hdrW 4 >>> 22))
    ∃ (kZ : Nat) (sZ : MmioState 32) (ownW1 : Nat → BitVec 32) (pad2F0 : Nat → UInt8),
      Boot0Steps env kZ st sZ ∧ sZ.mach.pc = pc64
        (if pos < 112 then 0x60006eb6#32 else 0x60006e1c#32) ∧
      sZ.mmioLog = st.mmioLog ∧ Bao1xMmioMemLayout sZ.mach.data.dmem ∧
      ((CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF1).asSep ⋆
       (CryptoRegionV2.word spBase 16 stackW).asSep ⋆
         (CryptoRegionV2.byte (spBase + 132#32) 128 pad2F0).asSep ⋆
       (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
       ((CryptoRegionV2.byte (spBase + 68#32) 64 (fun _ => 0)).asSep ⋆
        (CryptoRegionV2.word (spBase + 260#32) 11 ownW1).asSep ⋆
        (CryptoRegionV2.word (spBase + 64#32) 1 (fun i => stackW (16 + i))).asSep ⋆
        (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF0).asSep ⋆
        (CryptoRegionV2.word outPtr 16 outW).asSep ⋆ frame)) sZ.mach.data.dmem ∧
      sZ.mach.data.regs.get .sp = spBase + 64#32 ∧ sZ.mach.data.regs.get .s2 = outPtr ∧
      sZ.mach.data.regs.get .s3 = hasherPtr + 32#32 ∧ sZ.mach.data.regs.get .s4 = w3 ∧
      sZ.mach.data.regs.get .s6 = w2 ∧ sZ.mach.data.regs.get .s7 = w1 ∧
      sZ.mach.data.regs.get .s8 = hasherPtr ∧ sZ.mach.data.regs.get .s9 = w0 ∧
      sZ.mach.data.regs.get .s10 = st.mach.data.regs.get .s10 ∧
      sZ.mach.data.regs.get .s11 = st.mach.data.regs.get .s11 ∧
      ownW1 10 = ra ∧
      ⟨ownW1 9, ownW1 8, ownW1 7, ownW1 6, ownW1 5, ownW1 4, ownW1 3, ownW1 2, ownW1 1, ownW1 0,
       st.mach.data.regs.X26, st.mach.data.regs.X27⟩ = rfCalleeRegs st.mach.data.regs := by
  intro blocks pos tail hdrW blkF1 tailF0 w0 w1 w2 w3
  have hT1a := chk_fin_1a; have hT1b := chk_fin_1b; have hT1c := chk_fin_1c
  have hBr := chk_fin_br; have hCM := chp_rvCal_mem
  have hPosLt : pos < 128 := Nat.mod_lt _ (by decide)
  rw [sha512HasherStateBytesWithPad_split hasherPtr payload pad1 pad2 hp1 hp2,
    wordRegionV2_congr hasherPtr 8 _ hdrW (fun i _ => by
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ <;> rfl)] at hMem
  let blkF0 : Nat → UInt8 := fun i => if i < pos then tail.getD i 0 else 0
  have hSpS1 := wordRegionV2_split_at spBase 16 60 stackW (by decide)
  rw [show BitVec.ofNat 32 (4 * 16) = 64#32 by decide] at hSpS1
  have hSpS2 := wordRegionV2_split_at (spBase + 64#32) 1 59 (fun i => stackW (16 + i)) (by decide)
  rw [BitVec.add_assoc, show (64#32 : BitVec 32) + BitVec.ofNat 32 4 = 68#32 by decide] at hSpS2
  have hSpS3 := wordRegionV2_split_at (spBase + 68#32) 16 43 (fun i => stackW (17 + i)) (by decide)
  rw [BitVec.add_assoc, show (68#32 : BitVec 32) + BitVec.ofNat 32 64 = 132#32 by decide] at hSpS3
  have hSpS4 := wordRegionV2_split_at (spBase + 132#32) 32 11 (fun i => stackW (33 + i)) (by decide)
  rw [BitVec.add_assoc, show (132#32 : BitVec 32) + BitVec.ofNat 32 128 = 260#32 by decide] at hSpS4
  obtain ⟨digF0, hDigF0⟩ := wordRegionV2_exists_byte (spBase + 68#32) 16 (fun i => stackW (17 + i))
  obtain ⟨pad2F0, hPad2F0⟩ :=
    wordRegionV2_exists_byte (spBase + 132#32) 32 (fun i => stackW (33 + i))
  have hStSp : (CryptoRegionV2.word spBase 76 stackW).asSep =
      (CryptoRegionV2.word (spBase + 260#32) 11 (fun i => stackW (65 + i))).asSep ⋆
      (CryptoRegionV2.byte (spBase + 68#32) 64 digF0).asSep ⋆
      ((CryptoRegionV2.word spBase 16 stackW).asSep ⋆
       (CryptoRegionV2.byte (spBase + 132#32) 128 pad2F0).asSep ⋆
       (CryptoRegionV2.word (spBase + 64#32) 1 (fun i => stackW (16 + i))).asSep) := by
    rw [show (76 : Nat) = 16 + 60 from rfl, hSpS1, show (60 : Nat) = 1 + 59 from rfl, hSpS2,
      wordRegionV2_congr _ 59 (fun i => stackW (16 + (1 + i))) (fun i => stackW (17 + i))
        (fun i _ => by rw [← Nat.add_assoc]), show (59 : Nat) = 16 + 43 from rfl, hSpS3,
      wordRegionV2_congr _ 43 (fun i => stackW (17 + (16 + i))) (fun i => stackW (33 + i))
        (fun i _ => by rw [← Nat.add_assoc]), show (43 : Nat) = 32 + 11 from rfl, hSpS4,
      wordRegionV2_congr _ 11 (fun i => stackW (33 + (32 + i))) (fun i => stackW (65 + i))
        (fun i _ => by rw [← Nat.add_assoc]), hDigF0, hPad2F0]
    simp only [Std.ExtHashMap.sep_assoc]
    rw [Std.ExtHashMap.sep_comm (CryptoRegionV2.byte (spBase + 132#32) 128 pad2F0).asSep,
        chp_sep_pull4,
        chp_sep_pull3 (A := (CryptoRegionV2.word spBase 16 stackW).asSep),
        Std.ExtHashMap.sep_comm
          (CryptoRegionV2.word (spBase + 64#32) 1 (fun i => stackW (16 + i))).asSep]
  rw [hStSp] at hMem
  let pad1Sep := (CryptoRegionV2.word (spBase + 64#32) 1 (fun i => stackW (16 + i))).asSep
  let stRest := (CryptoRegionV2.word spBase 16 stackW).asSep ⋆
    (CryptoRegionV2.byte (spBase + 132#32) 128 pad2F0).asSep ⋆ pad1Sep
  let hasherSep := (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
    (CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF0).asSep ⋆
    (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF0).asSep
  let outFrame := (CryptoRegionV2.word outPtr 16 outW).asSep ⋆ frame
  -- Step 1 (`tr_fin_sav_p1`, ALL 20 insns in 1 `rfl`!)
  let rf0 := st.mach.data.regs
  let ownW1 : Nat → BitVec 32 := fun j =>
    if j == 0 then rf0.X25 else if j == 1 then rf0.X24 else if j == 2 then rf0.X23 else
    if j == 3 then rf0.X22 else if j == 4 then rf0.X21 else if j == 5 then rf0.X20 else
    if j == 6 then rf0.X19 else if j == 7 then rf0.X18 else if j == 8 then rf0.X9 else
    if j == 9 then rf0.X8 else if j == 10 then rf0.X1 else stackW (65 + j)
  let mOwn0 : CryptoMemV2 :=
    ⟨.word (spBase + 260#32) 11 (fun i => stackW (65 + i)), .empty, .empty, .empty, .empty, .empty⟩
  let mOwn1 : CryptoMemV2 :=
    ⟨.word (spBase + 260#32) 11 ownW1, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 rf0 [(.sp, .ptr 0 (spBase + 260#32) 44#32)]
  have hAg0 : r0.agrees mOwn0 rf0 := mkCryptoRegsV2_agrees mOwn0 rf0 _ fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, by dsimp only [RVal.eval, rf0]; rw [hSp, BitVec.add_assoc]; rfl, rfl⟩
  let p1Rest := (CryptoRegionV2.byte (spBase + 68#32) 64 digF0).asSep ⋆
    (stRest ⋆ hasherSep ⋆ outFrame)
  obtain ⟨_, s1, hB1, hL1, ⟨hP1, hR1, hM1⟩, _, hLy1, _, hEq1⟩ := symV2_ckpt_layout env tr_fin_sav_p1
    (cs0 := ⟨PC_SHA512_FINALIZE, r0, mOwn0⟩) hT1a.1 (frame := p1Rest)
    (fun cs => (cs.pc, cs.mem, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
      (cs.regs.get .a2).eval, (cs.regs.get .ra).eval, (cs.regs.get .sp).eval,
      (cs.regs.get .s2).eval, (cs.regs.get .s3).eval, (cs.regs.get .s8).eval,
      (cs.regs.get .s10).eval, (cs.regs.get .s11).eval))
    (PC_MEMSET, mOwn1, spBase + 260#32 + (-192#32), 0#32, 64#32, 0x60006d32#32,
     spBase + 260#32 + (-196#32), 0#32 + rf0.X10, rf0.X11 + 32#32, 0#32 + rf0.X11, rf0.X26, rf0.X27)
    ⟨hPc, hAg0, cryptoMemV2_mk1_matches
      ⟨bv32_al_sram hSpSram (by decide : 260 ≤ 304) hSpAl (by decide),
       Nat.le_of_lt (bv32_nw_sram hSpSram (by decide : 260 + 44 ≤ 304))⟩
      (by dsimp only [p1Rest, stRest, pad1Sep, hasherSep, outFrame] at hMem ⊢
          simp only [Std.ExtHashMap.sep_assoc] at hMem ⊢; exact hMem)⟩
    ⟨chSramSub hSpSram (by decide : 260 + 44 ≤ 304), trivial, trivial, trivial, trivial,
      trivial⟩ hLayout rfl
  simp only [Prod.mk.injEq] at hEq1
  rcases hEq1 with ⟨e1P, e1M, e1A0, e1A1, e1A2, e1Ra, e1Sp, e1S2, e1S3, e1S8, e1S10, e1S11⟩
  have hM1' := (cryptoMemV2_mk1_unmatch (e1M ▸ hM1)).2
  -- Step 2: `memset(spBase + 68, 0, 64)`
  let ms1Rest := (CryptoRegionV2.word (spBase + 260#32) 11 ownW1).asSep ⋆
    (stRest ⋆ hasherSep ⋆ outFrame)
  obtain ⟨_, s2, hB2, hL2, hP2, _, hSp2, hCal2, hLy2, hM2⟩ :=
    bao1xBoot0_memset_zero_bytes_correct env s1 ms1Rest (spBase + 68#32) 0x60006d32#32 64 digF0 hLy1
      (hP1.trans (congrArg pc64 e1P)) (by rw [(hR1 .a0).1, e1A0, BitVec.add_assoc]; rfl)
      ((hR1 .a1).1.trans e1A1) ((hR1 .a2).1.trans e1A2) ((hR1 .ra).1.trans e1Ra) (by decide)
      (chSramSub hSpSram (by decide : 68 + 64 ≤ 304))
      (by dsimp only [p1Rest] at hM1'; dsimp only [ms1Rest]; exact chp_sep_pull2 ▸ hM1')
  have h2Sp : s2.mach.data.regs.get .sp = spBase + 64#32 := by
    rw [hSp2, (hR1 .sp).1, e1Sp, BitVec.add_assoc]; rfl
  have h2S2 : s2.mach.data.regs.get .s2 = outPtr := by
    rw [hCal2 .s2 hCM.1, (hR1 .s2).1, e1S2, BitVec.zero_add]; exact hA0
  have h2S3 : s2.mach.data.regs.get .s3 = hasherPtr + 32#32 := by
    rw [hCal2 .s3 hCM.2.1, (hR1 .s3).1, e1S3]; exact congrArg (· + 32#32) hA1
  have h2S8 : s2.mach.data.regs.get .s8 = hasherPtr := by
    rw [hCal2 .s8 hCM.2.2.1, (hR1 .s8).1, e1S8, BitVec.zero_add]; exact hA1
  have h2S10 : s2.mach.data.regs.get .s10 = rf0.X26 :=
    (hCal2 .s10 hCM.2.2.2.1).trans ((hR1 .s10).1.trans e1S10)
  have h2S11 : s2.mach.data.regs.get .s11 = rf0.X27 :=
    (hCal2 .s11 hCM.2.2.2.2).trans ((hR1 .s11).1.trans e1S11)
  -- Step 3: `LBU s5, 160(s8)` + `tr_fin_lwbl` + `tr_fin_bl1` + `tr_fin_bl2` + `SB a6, 0(t3)`
  let spKeep := (CryptoRegionV2.byte (spBase + 68#32) 64 (fun _ => 0)).asSep ⋆
    (CryptoRegionV2.word (spBase + 260#32) 11 ownW1).asSep ⋆ stRest ⋆ outFrame
  have hM2Grp : ((CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF0).asSep ⋆
      ((CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆ (CryptoRegionV2.byte (hasherPtr + 32#32) 128
            blkF0).asSep ⋆ spKeep)) s2.mach.data.dmem := by
    have h0 : (hasherSep ⋆ spKeep) s2.mach.data.dmem := by
      dsimp only [ms1Rest] at hM2; dsimp only [spKeep]
      simp only [Std.ExtHashMap.sep_assoc] at hM2 ⊢
      rw [chp_sep_pull4] at hM2; exact hM2
    dsimp only [hasherSep] at h0; simp only [Std.ExtHashMap.sep_assoc] at h0 ⊢
    rw [chp_sep_pull3] at h0; exact h0
  let rf2 := s2.mach.data.regs
  let mTf0 : CryptoMemV2 :=
    ⟨.byte (hasherPtr + 160#32) 8 tailF0, .empty, .empty, .empty, .empty, .empty⟩
  let r2 := mkCryptoRegsV2 rf2 [(.s8, .ptr 0 (hasherPtr + 160#32) (-160#32))]
  have hAg2 : r2.agrees mTf0 rf2 := mkCryptoRegsV2_agrees mTf0 rf2 _ fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, by dsimp only [RVal.eval, rf2]; rw [h2S8, BitVec.add_assoc]; simp, rfl⟩
  obtain ⟨_, s3, hB3, hL3, ⟨hP3, hR3, _⟩, _, hLy3, hD3Fn, hEq3⟩ := symV2_ckpt_layout env
    [(0x60006d32#32, 4, .LBU .s5 ⟨.s8, .int64 160⟩)] (cs0 := ⟨0x60006d32#32, r2, mTf0⟩) hT1a.2.1
    (frame := (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
      (CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF0).asSep ⋆ spKeep)
    (fun cs => (cs.pc, (cs.regs.get .s5).eval, (cs.regs.get .sp).eval, (cs.regs.get .s2).eval,
      (cs.regs.get .s3).eval, (cs.regs.get .s8).eval, (cs.regs.get .s10).eval,
      (cs.regs.get .s11).eval))
    (0x60006d36#32, (tailF0 0).toBitVec.zeroExtend 32, rf2.X2, rf2.X18, rf2.X19,
      hasherPtr + 160#32 + (-160#32), rf2.X26, rf2.X27)
    ⟨hP2, hAg2, cryptoMemV2_mk1_matches
      (Nat.le_of_lt (bv32_nw_sram hHSram (by decide : 160 + 8 ≤ 168))) hM2Grp⟩
    ⟨chSramSub hHSram (by decide : 160 + 8 ≤ 168), trivial, trivial, trivial, trivial,
      trivial⟩ hLy2 rfl
  simp only [Prod.mk.injEq] at hEq3
  rcases hEq3 with ⟨e3P, e3S5, e3Sp, e3S2, e3S3, e3S8, e3S10, e3S11⟩
  have hD3 : s3.mach.data.dmem = s2.mach.data.dmem := hD3Fn (by decide)
  have h3S5 : s3.mach.data.regs.get .s5 = BitVec.ofNat 32 pos := by
    rw [(hR3 .s5).1, e3S5]; apply BitVec.eq_of_toNat_eq
    have hPos256 : pos < 256 := Nat.lt_trans hPosLt (by decide)
    simp [tailF0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPos256,
      Nat.mod_eq_of_lt (Nat.lt_trans hPosLt (by decide) : pos < 2 ^ 32)]
  have h3S8 : s3.mach.data.regs.get .s8 = hasherPtr := by
    rw [(hR3 .s8).1, e3S8, BitVec.add_assoc]; simp
  let rf3 := s3.mach.data.regs
  let mHdr : CryptoMemV2 := ⟨.word hasherPtr 8 hdrW, .empty, .empty, .empty, .empty, .empty⟩
  let r3 := mkCryptoRegsV2 rf3 [(.s8, .ptr 0 hasherPtr 0#32)]
  have hAg3 : r3.agrees mHdr rf3 := mkCryptoRegsV2_agrees mHdr rf3 _ fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨Reg.noConfusion, by rw [RVal.eval, BitVec.add_zero]; exact h3S8, rfl⟩
  have hHNw : hasherPtr.toNat + 32 ≤ 2 ^ 32 := chp_hdr_nw hHSram
  obtain ⟨_, s4, hB4, hL4, ⟨hP4, hR4, _⟩, _, hLy4, hD4Fn, hEq4⟩ := symV2_ckpt_layout env tr_fin_lwbl
    (cs0 := ⟨0x60006d36#32, r3, mHdr⟩) hT1a.2.2
    (frame := (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF0).asSep ⋆
      (CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF0).asSep ⋆ spKeep)
    (fun cs => (cs.pc, (cs.regs.get .t2).eval, (cs.regs.get .t1).eval, (cs.regs.get .t3).eval,
      (cs.regs.get .t0).eval, (cs.regs.get .sp).eval, (cs.regs.get .s2).eval,
      (cs.regs.get .s3).eval, (cs.regs.get .s5).eval, (cs.regs.get .s8).eval,
      (cs.regs.get .s10).eval, (cs.regs.get .s11).eval))
    (0x60006d46#32, hdrW 2, hdrW 3, hdrW 4, hdrW 5, rf3.X2, rf3.X18, rf3.X19, rf3.X21,
      hasherPtr + 0#32, rf3.X26, rf3.X27)
    ⟨hP3.trans (congrArg pc64 e3P), hAg3,
      cryptoMemV2_mk1_matches ⟨hHAl, hHNw⟩ (by
        rw [hD3]
        rw [Std.ExtHashMap.sep_assoc (CryptoRegionV2.word hasherPtr 8 hdrW).asSep, chp_sep_pull2,
            ← Std.ExtHashMap.sep_assoc
              (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF0).asSep] at hM2Grp
        exact hM2Grp)⟩
    ⟨chp_sram_shrink hHSram (by decide), trivial, trivial, trivial, trivial, trivial⟩ hLy3 rfl
  simp only [Prod.mk.injEq] at hEq4
  rcases hEq4 with ⟨e4P, e4T2, e4T1, e4T3, e4T0, e4Sp, e4S2, e4S3, e4S5, e4S8, e4S10, e4S11⟩
  have hD4 : s4.mach.data.dmem = s2.mach.data.dmem := (hD4Fn (by decide)).trans hD3
  -- 53-insn bitlen in TWO fast `symV2_alu_ckpt` `rfl`s (`tr_fin_bl1`, `tr_fin_bl2`)!
  let rf4 := s4.mach.data.regs
  let rBl1 := mkCryptoRegsV2 rf4 [(.t2, .val (hdrW 2)), (.t1, .val (hdrW 3)), (.t3, .val (hdrW 4)),
    (.t0, .val (hdrW 5)), (.s5, .val (BitVec.ofNat 32 pos)), (.s3, .val (hasherPtr + 32#32))]
  have hAgBl1 : rBl1.agrees mEmpty rf4 := mkCryptoRegsV2_agrees mEmpty rf4 _ fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, (hR4 .t2).1.trans e4T2, trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .t1).1.trans e4T1, trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .t3).1.trans e4T3, trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .t0).1.trans e4T0, trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .s5).1.trans (e4S5.trans h3S5), trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .s3).1.trans (e4S3.trans ((hR3 .s3).1.trans (e3S3.trans h2S3))),
          trivial⟩
  let b0 := hdrW 2; let b1 := hdrW 3; let b2 := hdrW 4; let b3 := hdrW 5
  let pBv := BitVec.ofNat 32 pos
  obtain ⟨_, s5, hB5, hL5, ⟨hP5, hR5, hM5⟩, _, _, hD5Fn, hEq5⟩ := symV2_ckpt_layout env tr_fin_bl1
    (cs0 := ⟨0x60006d46#32, rBl1, mEmpty⟩) hT1b (frame := Eq s4.mach.data.dmem)
    (fun cs => (cs.pc, (cs.regs.get .a4).eval, (cs.regs.get .a6).eval, (cs.regs.get .a7).eval,
     (cs.regs.get .t4).eval, (cs.regs.get .a2).eval, (cs.regs.get .s4).eval, (cs.regs.get .s0).eval,
     (cs.regs.get .a1).eval, (cs.regs.get .s1).eval, (cs.regs.get .t5).eval, (cs.regs.get .t6).eval,
     (cs.regs.get .t1).eval, (cs.regs.get .t2).eval, (cs.regs.get .a3).eval, (cs.regs.get .t0).eval,
     (cs.regs.get .t3).eval, (cs.regs.get .sp).eval, (cs.regs.get .s2).eval, (cs.regs.get .s3).eval,
     (cs.regs.get .s5).eval, (cs.regs.get .s8).eval, (cs.regs.get .s10).eval,
     (cs.regs.get .s11).eval))
    (0x60006db4#32, 0xff00#32, 128#32, 127#32, b2 >>> 22, b3 <<< 10, b1 >>> 22, b2 <<< 10,
      b0 >>> 22, b1 <<< 10, pBv <<< 27, (b0 <<< 10) ||| (pBv <<< 3),
      ((b0 <<< 2) &&& 0xff00#32) ||| ((b0 <<< 10) >>> 24),
      ((b1 <<< 2) &&& 0xff00#32) ||| ((b1 <<< 10) >>> 24),
      ((b2 <<< 2) &&& 0xff00#32) ||| ((b2 <<< 10) >>> 24),
      ((b3 <<< 2) &&& 0xff00#32) ||| ((b3 <<< 10) >>> 24),
      hasherPtr + 32#32 + pBv, rf4.X2, rf4.X18, hasherPtr + 32#32, pBv, rf4.X24, rf4.X26, rf4.X27)
    ⟨hP4.trans (congrArg pc64 e4P), hAgBl1, mEmpty_matches _⟩
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hLy4 rfl
  simp only [Prod.mk.injEq] at hEq5
  rcases hEq5 with ⟨e5P, e5a4, e5a6, e5a7, e5t4, e5a2, e5s4, e5s0, e5a1, e5s1, e5t5, e5t6, e5t1,
    e5t2, e5a3, e5t0, e5t3, e5sp, e5s2, e5s3, e5s5, e5s8, e5s10, e5s11⟩
  have hD5 : s5.mach.data.dmem = s2.mach.data.dmem := (hD5Fn (by decide)).trans hD4
  let rf5 := s5.mach.data.regs
  let rBl2 := mkCryptoRegsV2 rf5 [(.a4, .val 0xff00#32), (.t4, .val (b2 >>> 22)),
    (.a2, .val (b3 <<< 10)), (.s4, .val (b1 >>> 22)), (.s0, .val (b2 <<< 10)),
    (.a1, .val (b0 >>> 22)), (.s1, .val (b1 <<< 10)), (.t5, .val (pBv <<< 27)),
    (.t6, .val ((b0 <<< 10) ||| (pBv <<< 3))),
    (.t1, .val (((b0 <<< 2) &&& 0xff00#32) ||| ((b0 <<< 10) >>> 24))),
    (.t2, .val (((b1 <<< 2) &&& 0xff00#32) ||| ((b1 <<< 10) >>> 24))),
    (.a3, .val (((b2 <<< 2) &&& 0xff00#32) ||| ((b2 <<< 10) >>> 24))),
    (.t0, .val (((b3 <<< 2) &&& 0xff00#32) ||| ((b3 <<< 10) >>> 24)))]
  have hAgBl2 : rBl2.agrees mEmpty rf5 := mkCryptoRegsV2_agrees mEmpty rf5 _ fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨Reg.noConfusion, (hR5 .a4).1.trans e5a4, trivial⟩
    · exact ⟨Reg.noConfusion, (hR5 .t4).1.trans e5t4, trivial⟩
    · exact ⟨Reg.noConfusion, (hR5 .a2).1.trans e5a2, trivial⟩
    · exact ⟨Reg.noConfusion, (hR5 .s4).1.trans e5s4, trivial⟩
    · exact ⟨Reg.noConfusion, (hR5 .s0).1.trans e5s0, trivial⟩
    · exact ⟨Reg.noConfusion, (hR5 .a1).1.trans e5a1, trivial⟩
    · exact ⟨Reg.noConfusion, (hR5 .s1).1.trans e5s1, trivial⟩
    · exact ⟨Reg.noConfusion, (hR5 .t5).1.trans e5t5, trivial⟩
    · exact ⟨Reg.noConfusion, (hR5 .t6).1.trans e5t6, trivial⟩
    · exact ⟨Reg.noConfusion, (hR5 .t1).1.trans e5t1, trivial⟩
    · exact ⟨Reg.noConfusion, (hR5 .t2).1.trans e5t2, trivial⟩
    · exact ⟨Reg.noConfusion, (hR5 .a3).1.trans e5a3, trivial⟩
    · exact ⟨Reg.noConfusion, (hR5 .t0).1.trans e5t0, trivial⟩
  obtain ⟨_, s6, hB6, hL6, ⟨hP6, hR6, _⟩, _, _, hD6Fn, hEq6⟩ := symV2_ckpt_layout env tr_fin_bl2
    (cs0 := ⟨0x60006db4#32, rBl2, mEmpty⟩) hT1c.1 (frame := Eq s5.mach.data.dmem)
    (fun cs => (cs.pc, (cs.regs.get .s9).eval, (cs.regs.get .s7).eval, (cs.regs.get .s6).eval,
     (cs.regs.get .s4).eval, (cs.regs.get .t3).eval, (cs.regs.get .a6).eval, (cs.regs.get .a7).eval,
     (cs.regs.get .sp).eval, (cs.regs.get .s2).eval, (cs.regs.get .s3).eval, (cs.regs.get .s5).eval,
     (cs.regs.get .s8).eval, (cs.regs.get .s10).eval, (cs.regs.get .s11).eval))
    (0x60006df6#32, ((pBv <<< 27) ||| (((b0 <<< 2) &&& 0xff00#32) ||| ((b0 <<< 10) >>> 24))) |||
        ((((b0 <<< 10) ||| (pBv <<< 3)) &&& 0xff00#32) <<< 8),
      (((b0 >>> 22) <<< 24) ||| (((b1 <<< 2) &&& 0xff00#32) ||| ((b1 <<< 10) >>> 24))) |||
        ((((b1 <<< 10) ||| (b0 >>> 22)) &&& 0xff00#32) <<< 8),
      (((b1 >>> 22) <<< 24) ||| (((b2 <<< 2) &&& 0xff00#32) ||| ((b2 <<< 10) >>> 24))) |||
        ((((b2 <<< 10) ||| (b1 >>> 22)) &&& 0xff00#32) <<< 8),
      (((b2 >>> 22) <<< 24) ||| (((b3 <<< 2) &&& 0xff00#32) ||| ((b3 <<< 10) >>> 24))) |||
        ((((b3 <<< 10) ||| (b2 >>> 22)) &&& 0xff00#32) <<< 8),
      rf5.X28, rf5.X16, rf5.X17, rf5.X2, rf5.X18, rf5.X19, rf5.X21, rf5.X24, rf5.X26, rf5.X27)
    ⟨hP5.trans (congrArg pc64 e5P), hAgBl2, mEmpty_matches _⟩
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ (hD5 ▸ hLy2) rfl
  simp only [Prod.mk.injEq] at hEq6
  rcases hEq6 with ⟨e6P, e6s9, e6s7, e6s6, e6s4, e6t3, e6a6, e6a7, e6sp, e6s2, e6s3, e6s5, e6s8,
      e6s10, e6s11⟩
  have hD6 : s6.mach.data.dmem = s2.mach.data.dmem := (hD6Fn (by decide)).trans hD5
  have hPosN : pBv.toNat = pos := bv32_ofNat_toNat_lt _ (Nat.lt_trans hPosLt (by decide))
  have h6s9 : s6.mach.data.regs.get .s9 = w0 := (hR6 .s9).1.trans (e6s9.trans
      (bswap32_shift10_low_eq b0 pBv (hPosN.symm ▸ hPosLt)))
  have h6s7 : s6.mach.data.regs.get .s7 = w1 :=
    (hR6 .s7).1.trans (e6s7.trans (bswap32_shift10_eq b1 b0))
  have h6s6 : s6.mach.data.regs.get .s6 = w2 :=
    (hR6 .s6).1.trans (e6s6.trans (bswap32_shift10_eq b2 b1))
  have h6s4 : s6.mach.data.regs.get .s4 = w3 :=
    (hR6 .s4).1.trans (e6s4.trans (bswap32_shift10_eq b3 b2))
  have h6t3 : s6.mach.data.regs.get .t3 = hasherPtr + 32#32 + pBv :=
    (hR6 .t3).1.trans (e6t3.trans ((hR5 .t3).1.trans e5t3))
  have h6a6 : s6.mach.data.regs.get .a6 = 128#32 :=
    (hR6 .a6).1.trans (e6a6.trans ((hR5 .a6).1.trans e5a6))
  have h6a7 : s6.mach.data.regs.get .a7 = 127#32 :=
    (hR6 .a7).1.trans (e6a7.trans ((hR5 .a7).1.trans e5a7))
  have h6sp : s6.mach.data.regs.get .sp = spBase + 64#32 :=
    (hR6 .sp).1.trans (e6sp.trans ((hR5 .sp).1.trans
          (e5sp.trans ((hR4 .sp).1.trans (e4Sp.trans ((hR3 .sp).1.trans (e3Sp.trans h2Sp)))))))
  have h6s2 : s6.mach.data.regs.get .s2 = outPtr :=
    (hR6 .s2).1.trans (e6s2.trans ((hR5 .s2).1.trans
          (e5s2.trans ((hR4 .s2).1.trans (e4S2.trans ((hR3 .s2).1.trans (e3S2.trans h2S2)))))))
  have h6s3 : s6.mach.data.regs.get .s3 = hasherPtr + 32#32 :=
    (hR6 .s3).1.trans (e6s3.trans ((hR5 .s3).1.trans e5s3))
  have h6s5 : s6.mach.data.regs.get .s5 = pBv :=
    (hR6 .s5).1.trans (e6s5.trans ((hR5 .s5).1.trans e5s5))
  have h6s8 : s6.mach.data.regs.get .s8 = hasherPtr := (hR6 .s8).1.trans (e6s8.trans
      ((hR5 .s8).1.trans (e5s8.trans ((hR4 .s8).1.trans (e4S8.trans (BitVec.add_zero _))))))
  have h6s10 : s6.mach.data.regs.get .s10 = rf0.X26 :=
    (hR6 .s10).1.trans (e6s10.trans ((hR5 .s10).1.trans (e5s10.trans ((hR4 .s10).1.trans
          (e4S10.trans ((hR3 .s10).1.trans (e3S10.trans h2S10)))))))
  have h6s11 : s6.mach.data.regs.get .s11 = rf0.X27 :=
    (hR6 .s11).1.trans (e6s11.trans ((hR5 .s11).1.trans (e5s11.trans ((hR4 .s11).1.trans
          (e4S11.trans ((hR3 .s11).1.trans (e3S11.trans h2S11)))))))
  -- Step 4: `SB a6, 0(t3)` (writes `0x80` at `hasherPtr + 32 + pos`) + `BEQ s5, a7, 34`
  let rf6 := s6.mach.data.regs
  let mBlk0 : CryptoMemV2 :=
    ⟨.byte (hasherPtr + 32#32) 128 blkF0, .empty, .empty, .empty, .empty, .empty⟩
  let r6 := mkCryptoRegsV2 rf6 [(.t3, .ptr 0 (hasherPtr + 32#32) pBv), (.a6, .val 128#32)]
  have hAg6 : r6.agrees mBlk0 rf6 := mkCryptoRegsV2_agrees mBlk0 rf6 _ fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl; exact ⟨Reg.noConfusion, h6t3, rfl⟩
    exact ⟨Reg.noConfusion, h6a6, trivial⟩
  have hRunSb : cryptoSymTraceV2 [(0x60006df6#32, 4, .SB .a6 ⟨.t3, .int64 0⟩)]
      ⟨0x60006df6#32, r6, mBlk0⟩ = some ⟨0x60006dfa#32, r6, mBlk0.set 0
        (.byte (hasherPtr + 32#32) 128 (fun j => if j == pos then 0x80 else blkF0 j))⟩ := by
    have h1 := symV2_sb0_byte 4 .a6 .t3 0x60006df6#32 (hasherPtr + 32#32) 128#32 0 128 blkF0 pBv r6
      mBlk0 rfl rfl rfl (by rw [hPosN]; exact hPosLt)
    rw [hPosN] at h1; exact symV2_cons rfl h1 rfl
  let sbFrame := (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
    (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF0).asSep ⋆ spKeep
  obtain ⟨s7, hB7, hL7, ⟨hP7, hR7, hM7⟩, _, hLy7, _⟩ := cryptoSymTraceV2_sound_layout env
    [(0x60006df6#32, 4, .SB .a6 ⟨.t3, .int64 0⟩)] (cs := ⟨0x60006df6#32, r6, mBlk0⟩)
    (frame := sbFrame) hT1c.2.1
    ⟨hP6.trans (congrArg pc64 e6P), hAg6, cryptoMemV2_mk1_matches
      (Nat.le_of_lt (bv32_nw_sram hHSram (by decide : 32 + 128 ≤ 168)))
      (by rw [hD6]; dsimp only [sbFrame]; simp only [Std.ExtHashMap.sep_assoc] at hM2Grp ⊢
          rw [chp_sep_pull3,
              chp_sep_pull2 (A := (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF0).asSep)]
            at hM2Grp
          exact hM2Grp)⟩
    ⟨chSramSub hHSram (by decide : 32 + 128 ≤ 168), trivial, trivial, trivial, trivial,
      trivial⟩ (hD6 ▸ hLy2) hRunSb
  dsimp only at hP7; have hM7' := (cryptoMemV2_mk1_unmatch hM7).2
  rw [byteRegionV2_congr (hasherPtr + 32#32) 128 _ blkF1 (fun j _ => by
    dsimp only [blkF0, blkF1]; by_cases hj : j = pos
    · rw [hj]; simp
    · simp [beq_eq_false_iff_ne.mpr hj, hj])] at hM7'
  obtain ⟨s8, hS8, hP8, hR8, hD8, hL8⟩ :=
    boot0Step_br_ex (env := env) .beq hP7 hBr.1 (fun _ => by decide)
  have hBeq127 : BrKind.beq.eval (s7.mach.data.regs.get .s5) (s7.mach.data.regs.get .a7) =
      decide (pos = 127) := by
    rw [(hR7 .s5).1, (hR7 .a7).1]; change BrKind.beq.eval (rf6.get .s5) (rf6.get .a7) = _
    rw [h6s5, h6a7]; unfold BrKind.eval
    by_cases hp : pos = 127
    · rw [show pBv = 127#32 by dsimp only [pBv]; rw [hp], hp]; decide
    · simp [hp, show pBv ≠ 127#32 from fun heq => hp
        (by have := congrArg BitVec.toNat heq; rw [hPosN] at this; exact this)]
  rw [show (if BrKind.beq.eval (s7.mach.data.regs.get .s5) (s7.mach.data.regs.get .a7) = true then
        0x60006dfa#32 + (34 : Int64).toBitVec.setWidth 32 else 0x60006dfa#32 + 4#32) =
      if pos = 127 then 0x60006e1c#32 else 0x60006dfe#32 by
    rw [hBeq127]; by_cases h : pos = 127 <;> simp [h] <;> decide] at hP8
  let restTail := (CryptoRegionV2.byte (spBase + 68#32) 64 (fun _ => 0)).asSep ⋆
    (CryptoRegionV2.word (spBase + 260#32) 11 ownW1).asSep ⋆ pad1Sep ⋆
    (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF0).asSep ⋆ outFrame
  have hM8Re : ((CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF1).asSep ⋆
      (CryptoRegionV2.word spBase 16 stackW).asSep ⋆
      (CryptoRegionV2.byte (spBase + 132#32) 128 pad2F0).asSep ⋆
      (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆ restTail) s8.mach.data.dmem := by
    rw [hD8]
    let digOwn := (CryptoRegionV2.byte (spBase + 68#32) 64 (fun _ => 0)).asSep ⋆
      (CryptoRegionV2.word (spBase + 260#32) 11 ownW1).asSep
    dsimp only [sbFrame] at hM7'
    change ((CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF1).asSep ⋆
      ((CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
       (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF0).asSep ⋆
       (digOwn ⋆ stRest ⋆ outFrame))) _ at hM7'
    change ((CryptoRegionV2.byte (hasherPtr + 32#32) 128 blkF1).asSep ⋆
      (CryptoRegionV2.word spBase 16 stackW).asSep ⋆
      (CryptoRegionV2.byte (spBase + 132#32) 128 pad2F0).asSep ⋆
      (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
      (digOwn ⋆ pad1Sep ⋆ (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF0).asSep ⋆ outFrame)) _
    dsimp only [stRest] at hM7'; simp only [Std.ExtHashMap.sep_assoc] at hM7' ⊢
    rw [chp_sep_pull4 (A := (CryptoRegionV2.word hasherPtr 8 hdrW).asSep),
        chp_sep_pull4 (A := (CryptoRegionV2.word hasherPtr 8 hdrW).asSep),
        chp_sep_push3 (A := (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF0).asSep)] at hM7'
    exact hM7'
  have hCal8 : rfCalleeRegs s8.mach.data.regs = rfCalleeRegs rf6 := hR8 ▸ calleeRegs_rf_eq hR7 rfl
  have hSp8 : s8.mach.data.regs.get .sp = spBase + 64#32 := hR8 ▸ (hR7 .sp).1.trans h6sp
  have hT38 : s8.mach.data.regs.get .t3 = hasherPtr + 32#32 + pBv := hR8 ▸ (hR7 .t3).1
  have hPadDone := sha512_finalize_zero_pad env spBase hasherPtr pos blkF1
    ((CryptoRegionV2.word spBase 16 stackW).asSep ⋆
     (CryptoRegionV2.byte (spBase + 132#32) 128 pad2F0).asSep ⋆
     (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆ restTail)
    s8 hPosLt hHSram (hD8 ▸ hLy7) hP8 hSp8 ((congrArg CalleeRegs.s5 hCal8).trans h6s5) hT38
    (fun i h1 _ => by dsimp only [blkF1]
                      simp only [Nat.not_lt.mpr (Nat.le_of_lt h1), Nat.ne_of_gt h1, ↓reduceIte])
    (by simpa only [Std.ExtHashMap.sep_assoc] using hM8Re)
  obtain ⟨_, sZ, hBZ, hPcZ, hLZ, hLyZ, hMZ, hSpZ, hCalZ⟩ := hPadDone
  have hCalZ' : rfCalleeRegs sZ.mach.data.regs = rfCalleeRegs rf6 := hCalZ.trans hCal8
  refine ⟨_, sZ, ownW1, pad2F0, ((((((hB1.trans hB2).trans hB3).trans hB4).trans hB5).trans
        hB6).trans (hB7.trans (boot0Steps_one hS8))).trans hBZ,
    hPcZ, by rw [hLZ, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL1], hLyZ,
    by simpa only [restTail, pad1Sep, outFrame, Std.ExtHashMap.sep_assoc] using hMZ, hSpZ,
    (congrArg CalleeRegs.s2 hCalZ').trans h6s2, (congrArg CalleeRegs.s3 hCalZ').trans h6s3,
    (congrArg CalleeRegs.s4 hCalZ').trans h6s4, (congrArg CalleeRegs.s6 hCalZ').trans h6s6,
    (congrArg CalleeRegs.s7 hCalZ').trans h6s7, (congrArg CalleeRegs.s8 hCalZ').trans h6s8,
    (congrArg CalleeRegs.s9 hCalZ').trans h6s9, (congrArg CalleeRegs.s10 hCalZ').trans h6s10,
    (congrArg CalleeRegs.s11 hCalZ').trans h6s11, hRa, rfl⟩

private theorem ch_glue_word2 (base : BitVec 32) (n1 n2 : Nat) (w1 w2 : Nat → BitVec 32)
    (hWrap : 4 * (n1 + n2) ≤ 2 ^ 32) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.word base n1 w1).asSep ⋆
      (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * n1)) n2 w2).asSep =
      (CryptoRegionV2.word base (n1 + n2) w).asSep := by
  let w : Nat → BitVec 32 := fun i => if i < n1 then w1 i else w2 (i - n1)
  refine ⟨w, ?_⟩
  rw [wordRegionV2_split_at base n1 n2 w hWrap,
      wordRegionV2_congr base n1 w1 w (fun i hi => by simp only [w, hi, ↓reduceIte]),
      wordRegionV2_congr (base + BitVec.ofNat 32 (4 * n1)) n2 w2 (fun i => w (n1 + i))
        (fun i _ => by simp only [w, Nat.not_lt.mpr (Nat.le_add_right n1 i), ↓reduceIte,
          Nat.add_sub_cancel_left])]

private theorem ch_glue_stack76 (spBase : BitVec 32)
    (w0 w1 w2 w3 w4 w5 w6 : Nat → BitVec 32) :
    ∃ stackW' : Nat → BitVec 32,
      (CryptoRegionV2.word spBase 12 w0).asSep ⋆
      (CryptoRegionV2.word (spBase + 48#32) 4 w1).asSep ⋆
      (CryptoRegionV2.word (spBase + 64#32) 1 w2).asSep ⋆
      (CryptoRegionV2.word (spBase + 68#32) 16 w3).asSep ⋆
      (CryptoRegionV2.word (spBase + 132#32) 16 w4).asSep ⋆
      (CryptoRegionV2.word (spBase + 196#32) 16 w5).asSep ⋆
      (CryptoRegionV2.word (spBase + 260#32) 11 w6).asSep =
      (CryptoRegionV2.word spBase 76 stackW').asSep := by
  obtain ⟨g1, h1⟩ := ch_glue_word2 spBase 12 4 w0 w1 (by decide)
  obtain ⟨g2, h2⟩ := ch_glue_word2 spBase 16 1 g1 w2 (by decide)
  obtain ⟨g3, h3⟩ := ch_glue_word2 spBase 17 16 g2 w3 (by decide)
  obtain ⟨g4, h4⟩ := ch_glue_word2 spBase 33 16 g3 w4 (by decide)
  obtain ⟨g5, h5⟩ := ch_glue_word2 spBase 49 16 g4 w5 (by decide)
  obtain ⟨g6, h6⟩ := ch_glue_word2 spBase 65 11 g5 w6 (by decide)
  refine ⟨g6, ?_⟩
  rw [show (48#32 : BitVec 32) = BitVec.ofNat 32 (4 * 12) from rfl,
      show (64#32 : BitVec 32) = BitVec.ofNat 32 (4 * 16) from rfl,
      show (68#32 : BitVec 32) = BitVec.ofNat 32 (4 * 17) from rfl,
      show (132#32 : BitVec 32) = BitVec.ofNat 32 (4 * 33) from rfl,
      show (196#32 : BitVec 32) = BitVec.ofNat 32 (4 * 49) from rfl,
      show (260#32 : BitVec 32) = BitVec.ofNat 32 (4 * 65) from rfl,
      h1, h2, h3, h4, h5, h6]

private theorem ch_glue_hasher42 (hasherPtr : BitVec 32) (hdrW : Nat → BitVec 32)
    (blk : List UInt8) (hBlk : blk.length = 128) (tailF' : Nat → UInt8) :
    ∃ hasherW' : Nat → BitVec 32,
      (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
      Eq (blk.At (hasherPtr + 32#32)) ⋆
      (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF').asSep =
      (CryptoRegionV2.word hasherPtr 42 hasherW').asSep := by
  let blkW : Nat → BitVec 32 := fun j => bytesU32LEAt blk (4 * j)
  let tailW : Nat → BitVec 32 := fun j => bytesU32LEAt ((List.range 8).map tailF') (4 * j)
  obtain ⟨g1, h1⟩ := ch_glue_word2 hasherPtr 8 32 hdrW blkW (by decide)
  obtain ⟨g2, h2⟩ := ch_glue_word2 hasherPtr 40 2 g1 tailW (by decide)
  refine ⟨g2, ?_⟩
  rw [← wordRegionV2_bytesU32LEAt (hasherPtr + 32#32) 32 blk hBlk,
      byte_eq_word_bytesU32LEAt (hasherPtr + 160#32) 2 tailF',
      show (32#32 : BitVec 32) = BitVec.ofNat 32 (4 * 8) from rfl,
      show (160#32 : BitVec 32) = BitVec.ofNat 32 (4 * 40) from rfl, h1, h2]

/-- **Arbitrary-Padding Framed + Read-Address-Refined `Sha512::finalize` (`0x6000_6d02`,
`193` insns, `<= std3`):**
Generalizes `bao1xBoot0_sha512_finalize_framed` to arbitrary Rust `#[repr(Rust)]` struct-padding
bytes `pad1` (`28..31`, 4 B) and `pad2` (`161..167`, 7 B), matching real POR executions of
`v0.10.0` `bao1x-boot0.img` where `validate_image` leaves stack-residual padding untouched. -/
theorem bao1xBoot0_sha512_finalize_framed_withPad (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop) (spBase hasherPtr outPtr ra : BitVec 32)
    (stackW outW : Nat → BitVec 32) (payload pad1 pad2 : List UInt8)
    (hp1 : pad1.length = 4) (hp2 : pad2.length = 7)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hLive : CombohashDoneLiveness env)
    (hPc : st.mach.pc = pc64 PC_SHA512_FINALIZE)
    (hSp : st.mach.data.regs.get .sp = spBase + 304#32)
    (hA0 : st.mach.data.regs.get .a0 = outPtr) (hA1 : st.mach.data.regs.get .a1 = hasherPtr)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 304)
    (hHAl : hasherPtr.toNat % 4 = 0) (hHSram : InSramSpan hasherPtr 168)
    (hOAl : outPtr.toNat % 4 = 0) (hOSram : InSramSpan outPtr 64)
    (hMem : ((CryptoRegionV2.word spBase 76 stackW).asSep ⋆
      Eq ((sha512HasherStateBytesWithPad payload pad1 pad2).At hasherPtr) ⋆
      (CryptoRegionV2.word outPtr 16 outW).asSep ⋆ frame) st.mach.data.dmem) :
    ∃ (k : Nat) (st' : MmioState 32) (pfxR pfxPad : List (MmioEvent 32))
      (stackW' hasherW' rHi rLo : Nat → BitVec 32) (dBytes : List UInt8),
      Boot0Steps env k st st' ∧ st'.mmioLog = (pfxR ++ pfxPad) ++ st.mmioLog ∧
      dBytes.length = 64 ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 76 stackW').asSep ⋆
        (CryptoRegionV2.word hasherPtr 42 hasherW').asSep ⋆
        (CryptoRegionV2.byte outPtr 64 (fun i => dBytes.getD i 0)).asSep ⋆ frame) ∧
      HasOrderedMmio (pfxR ++ pfxPad) (combohashBlockStreamWrites ((sha512Pad payload).drop
            (128 * (payload.length / 128)))) ∧
      pfxR = (((List.range 8).map fun w =>
        [MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) (rHi w) 32,
         MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w)) (rLo w)
           32]).flatten).reverse ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfxPad → a = COMBOHASH_SFR_FR) ∧
      MmioEvent.write COMBOHASH_SFR_OPT2 4#32 32 ∉ pfxPad ∧
      ((∀ j < 16, ∀ v,
          HasMmioEvent (pfxR ++ pfxPad)
            (.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) v 32) →
          v = bytesU32LEAt (sha512 payload) (4 * j)) →
        dBytes = sha512 payload ∧
        HasOrderedMmio (pfxR ++ pfxPad) (combohashDigestReadEvents (sha512 payload)) ∧
        MemBytesAt st'.mach.data.dmem outPtr (sha512 payload) ∧
        (st'.mach.data.dmem =⋆
          (CryptoRegionV2.word spBase 76 stackW').asSep ⋆
          (CryptoRegionV2.word hasherPtr 42 hasherW').asSep ⋆
          (CryptoRegionV2.byte outPtr 64 (fun i => (sha512 payload).getD i 0)).asSep ⋆ frame)) ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 304#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem := by
  let blocks := payload.length / 128; let pos := payload.length % 128
  let tail := payload.drop (128 * blocks); have hCM := chp_rvCal_mem
  have hTailLen : tail.length = pos := by
    dsimp only [tail, blocks, pos]; rw [List.length_drop]
    exact Nat.sub_eq_of_eq_add (Nat.add_comm _ _ ▸ (Nat.div_add_mod payload.length 128).symm)
  let hdrW : Nat → BitVec 32 := fun i => match i with
    | 0 => HW_SEG_LKEY_MEM + 0x600#32 | 1 => 16#32
    | 2 => BitVec.ofNat 32 blocks | 3 => BitVec.ofNat 32 (blocks >>> 32)
    | 4 => BitVec.ofNat 32 (blocks >>> 64) | 5 => BitVec.ofNat 32 (blocks >>> 96)
    | 6 => HW_COMBOHASH_BASE | _ => bytesU32LEAt pad1 0
  let blkF1 : Nat → UInt8 := fun i => if i < pos then tail.getD i 0 else if i = pos then 0x80 else 0
  let tailF0 : Nat → UInt8 := fun i => if i == 0 then UInt8.ofNat pos else pad2.getD (i - 1) 0
  let w0 := bswap32 ((hdrW 2 <<< 10) ||| (BitVec.ofNat 32 pos <<< 3))
  let w1 := bswap32 ((hdrW 3 <<< 10) ||| (hdrW 2 >>> 22))
  let w2 := bswap32 ((hdrW 4 <<< 10) ||| (hdrW 3 >>> 22))
  let w3 := bswap32 ((hdrW 5 <<< 10) ||| (hdrW 4 >>> 22))
  let pad1Sep := (CryptoRegionV2.word (spBase + 64#32) 1 (fun i => stackW (16 + i))).asSep
  obtain ⟨_, sZ, ownW1, pad2F0, hBZ, hPcZ, hLZ, hLayZ, hMZ, hSpZ, hS2Z, hS3Z, hS4Z, hS6Z, hS7Z,
      hS8Z, hS9Z, hS10Z, hS11Z, hOwRa, hOwCal⟩ :=
    sha512_finalize_prologue env st frame spBase hasherPtr outPtr ra stackW outW
      payload pad1 pad2 hp1 hp2 hLayout hPc hSp hA0 hA1 hRa hSpAl hSpSram hHAl hHSram hMem
  let restTail := (CryptoRegionV2.byte (spBase + 68#32) 64 (fun _ => 0)).asSep ⋆
    (CryptoRegionV2.word (spBase + 260#32) 11 ownW1).asSep ⋆ pad1Sep ⋆
    (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF0).asSep ⋆
      (CryptoRegionV2.word outPtr 16 outW).asSep ⋆ frame
  have hPadEq := sha512Pad_drop_prefix_eq payload
  have hCompress : ∃ (kC : Nat) (sC : MmioState 32) (pfxPad : List (MmioEvent 32))
      (sw12 calW' pad2HiW' : Nat → BitVec 32) (pad2LoF' : Nat → UInt8) (blkOut : List UInt8),
      Boot0Steps env kC sZ sC ∧ sC.mach.pc = pc64 0x60006ed6#32 ∧
        sC.mmioLog = pfxPad ++ sZ.mmioLog ∧
      HasOrderedMmio pfxPad (combohashBlockStreamWrites ((sha512Pad payload).drop (128 * blocks))) ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfxPad → a = COMBOHASH_SFR_FR) ∧
      MmioEvent.write COMBOHASH_SFR_OPT2 4#32 32 ∉ pfxPad ∧
      blkOut.length = 128 ∧
      Bao1xMmioMemLayout sC.mach.data.dmem ∧ sC.mach.data.regs.get .sp = spBase + 64#32 ∧
      sC.mach.data.regs.get .s2 = outPtr ∧ sC.mach.data.regs.get .s8 = hasherPtr ∧
      sC.mach.data.regs.get .s10 = st.mach.data.regs.get .s10 ∧
        sC.mach.data.regs.get .s11 = st.mach.data.regs.get .s11 ∧
      ((CryptoRegionV2.word (spBase + 48#32) 4 calW').asSep ⋆
       (CryptoRegionV2.byte (spBase + 68#32) 64 (fun _ => 0)).asSep ⋆
       (CryptoRegionV2.byte (spBase + 132#32) 64 pad2LoF').asSep ⋆
       (CryptoRegionV2.word (spBase + 196#32) 16 pad2HiW').asSep ⋆
       (CryptoRegionV2.word (spBase + 260#32) 11 ownW1).asSep ⋆
       (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
       (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF0).asSep ⋆
       (CryptoRegionV2.word outPtr 16 outW).asSep ⋆
       (((CryptoRegionV2.word spBase 12 sw12).asSep ⋆ Eq (blkOut.At (hasherPtr + 32#32))) ⋆
        pad1Sep ⋆ frame)) sC.mach.data.dmem := by
    have hRe : ∀ (pad2LoF' : Nat → UInt8) (calW' pad2HiW' : Nat → BitVec 32)
        (blkSep : Mem 32 → Prop) (m : Mem 32),
        ((CryptoRegionV2.word (spBase + 48#32) 4 calW').asSep ⋆
         (CryptoRegionV2.byte (spBase + 132#32) 64 pad2LoF').asSep ⋆
         (CryptoRegionV2.word (spBase + 196#32) 16 pad2HiW').asSep ⋆
         (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆ blkSep ⋆ restTail) m →
        ((CryptoRegionV2.word (spBase + 48#32) 4 calW').asSep ⋆
         (CryptoRegionV2.byte (spBase + 68#32) 64 (fun _ => 0)).asSep ⋆
         (CryptoRegionV2.byte (spBase + 132#32) 64 pad2LoF').asSep ⋆
         (CryptoRegionV2.word (spBase + 196#32) 16 pad2HiW').asSep ⋆
         (CryptoRegionV2.word (spBase + 260#32) 11 ownW1).asSep ⋆
         (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
         (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF0).asSep ⋆
         (CryptoRegionV2.word outPtr 16 outW).asSep ⋆ (blkSep ⋆ pad1Sep ⋆ frame)) m := by
      intro pad2LoF' calW' pad2HiW' blkSep m hm
      let gPad := (CryptoRegionV2.byte (spBase + 132#32) 64 pad2LoF').asSep ⋆
        (CryptoRegionV2.word (spBase + 196#32) 16 pad2HiW').asSep
      have h0 : ((CryptoRegionV2.word (spBase + 48#32) 4 calW').asSep ⋆ gPad ⋆
          (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆ blkSep ⋆ restTail) m := by
        dsimp only [gPad]; simp only [Std.ExtHashMap.sep_assoc] at hm ⊢; exact hm
      dsimp only [restTail] at h0; simp only [Std.ExtHashMap.sep_assoc] at h0
      rw [chp_sep_pull4 (A := gPad),
          chp_sep_pull3 (A := (CryptoRegionV2.word hasherPtr 8 hdrW).asSep),
          chp_sep_pull3 (A := blkSep), chp_sep_pull3 (A := blkSep)] at h0
      dsimp only [gPad] at h0; simp only [Std.ExtHashMap.sep_assoc] at h0 ⊢; exact h0
    by_cases hLt112 : payload.length % 128 < 112
    · simp only [hLt112, ↓reduceIte] at hPcZ hPadEq
      obtain ⟨_, a3, pfxA, sw12, calW', pad2HiW', blkOut, hBA, hPa3, hLa3, hOrdA, hRdsA, hNoOA,
        hBlkL, hLayA, hSpA, hCalA, hMa3⟩ :=
        sha512_finalize_branchA env spBase hasherPtr stackW hdrW blkF1 pad2F0 tail payload
        w3 w2 w1 w0 restTail sZ hLayZ hLive hPcZ hSpZ hS3Z hS4Z hS6Z hS7Z hS8Z hS9Z rfl hSpAl
        hSpSram hHAl hHSram hLt112 hTailLen (fun _ _ => rfl) (u128ToBytesBE_eq_bswap32 payload) hMZ
      refine ⟨_, a3, pfxA, sw12, calW', pad2HiW', pad2F0, blkOut, hBA, hPa3, hLa3,
        hPadEq.symm ▸ hOrdA, hRdsA, hNoOA, hBlkL, hLayA, hSpA,
        (hCalA .s2 hCM.1).trans hS2Z, (hCalA .s8 hCM.2.2.1).trans hS8Z,
        (hCalA .s10 hCM.2.2.2.1).trans hS10Z, (hCalA .s11 hCM.2.2.2.2).trans hS11Z,
        hRe pad2F0 calW' pad2HiW' _ _ hMa3⟩
    · simp only [hLt112, ↓reduceIte] at hPcZ hPadEq
      obtain ⟨_, b6, pfxB, sw12, calW', pad2HiW', pad2LoF', blkOut, hBB, hPb6, hLb6, hOrdB, hRdsB,
        hNoOB, hBlkL, hLayB, hSpB, hS2B, hS8B, hS10B, hS11B, hMb6⟩ :=
        sha512_finalize_branchB env spBase hasherPtr stackW hdrW
        blkF1 pad2F0 tail payload w3 w2 w1 w0 restTail sZ hLayZ hLive hPcZ hSpZ hS3Z hS4Z hS6Z hS7Z
        hS8Z hS9Z rfl hSpAl hSpSram hHAl hHSram hLt112 hTailLen (fun _ _ => rfl)
        (u128ToBytesBE_eq_bswap32 payload) hMZ
      refine ⟨_, b6, pfxB, sw12, calW', pad2HiW', pad2LoF', blkOut, hBB, hPb6, hLb6,
        hPadEq.symm ▸ hOrdB, hRdsB, hNoOB, hBlkL, hLayB, hSpB,
        hS2B.trans hS2Z, hS8B.trans hS8Z, hS10B.trans hS10Z, hS11B.trans hS11Z,
        hRe pad2LoF' calW' pad2HiW' _ _ hMb6⟩
  obtain ⟨_, sC, pfxPad, sw12, calW', pad2HiW', pad2LoF', blkOut, hBComp, hPcC, hLC, hOrdPad,
    hRdsPad, hNoOPad, hBlkL, hLayC, hSpC, hS2C, hS8C, hS10C, hS11C, hMC⟩ := hCompress
  obtain ⟨_, sF, pfxR, rHi, rLo, calW2, tailF', hBTail, hPcF, hLF, hLayF, hPfxREq,
    ⟨hOutF, hSepF⟩, hSpF, hCalF⟩ :=
    sha512_finalize_tail env spBase hasherPtr outPtr ra (st.mach.data.regs.get .s10)
      (st.mach.data.regs.get .s11) calW' ownW1 hdrW outW pad2HiW' (fun _ => 0) pad2LoF' tailF0
      (((CryptoRegionV2.word spBase 12 sw12).asSep ⋆ Eq (blkOut.At (hasherPtr + 32#32))) ⋆
        pad1Sep ⋆ frame)
      sC hLayC hPcC hSpC hS2C hS8C hS10C hS11C hOwRa hRaAl rfl rfl hSpAl
      hSpSram hHAl hHSram hOAl hOSram hMC
  let dBytes := (List.range 64).map fun idx =>
    let w := idx / 8; let b := idx % 8
    if b < 4 then UInt8.ofBitVec ((rLo w >>> (8 * b)).setWidth 8)
    else UInt8.ofBitVec ((rHi w >>> (8 * (b - 4))).setWidth 8)
  let dWords : Nat → BitVec 32 := fun j => bytesU32LEAt dBytes (4 * j)
  obtain ⟨stackW', hGlueSt⟩ :=
    ch_glue_stack76 spBase sw12 calW2 (fun i => stackW (16 + i)) dWords dWords pad2HiW' ownW1
  obtain ⟨hasherW', hGlueH⟩ := ch_glue_hasher42 hasherPtr hdrW blkOut hBlkL tailF'
  have hSepGlued : ((CryptoRegionV2.word spBase 76 stackW').asSep ⋆
      (CryptoRegionV2.word hasherPtr 42 hasherW').asSep ⋆
      Eq (dBytes.At outPtr) ⋆ frame) sF.mach.data.dmem := by
    rw [← hGlueSt, ← hGlueH]
    let mid4 := (CryptoRegionV2.word (spBase + 68#32) 16 dWords).asSep ⋆
      (CryptoRegionV2.word (spBase + 132#32) 16 dWords).asSep ⋆
      (CryptoRegionV2.word (spBase + 196#32) 16 pad2HiW').asSep ⋆
      (CryptoRegionV2.word (spBase + 260#32) 11 ownW1).asSep
    have h0 : ((CryptoRegionV2.word (spBase + 48#32) 4 calW2).asSep ⋆ mid4 ⋆
        (CryptoRegionV2.word hasherPtr 8 hdrW).asSep ⋆
        (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF').asSep ⋆
        Eq (dBytes.At outPtr) ⋆
        (CryptoRegionV2.word spBase 12 sw12).asSep ⋆ Eq (blkOut.At (hasherPtr + 32#32)) ⋆
        pad1Sep ⋆ frame) sF.mach.data.dmem := by
      dsimp only [mid4, dWords, dBytes] at hSepF ⊢
      simp only [Std.ExtHashMap.sep_assoc] at hSepF ⊢; exact hSepF
    simp only [Std.ExtHashMap.sep_assoc] at h0
    rw [chp_sep_pull6,
        chp_sep_pull4 (A := (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF').asSep),
        chp_sep_pull3 (A := mid4),
        chp_sep_pull3 (A := (CryptoRegionV2.byte (hasherPtr + 160#32) 8 tailF').asSep)] at h0
    dsimp only [mid4, pad1Sep, dWords, dBytes] at h0 ⊢
    simp only [Std.ExtHashMap.sep_assoc] at h0 ⊢; exact h0
  have hDBytesLen : dBytes.length = 64 := by simp [dBytes]
  have hDByteEq : Eq (dBytes.At outPtr) =
      (CryptoRegionV2.byte outPtr 64 (fun i => dBytes.getD i 0)).asSep := by
    have hL : (List.range 64).map (fun i => dBytes.getD i 0) = dBytes := by
      apply List.ext_getElem (by simp [hDBytesLen]); intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi2, Option.getD_some]
    change Eq (dBytes.At outPtr) = Eq (((List.range 64).map (fun i => dBytes.getD i 0)).At outPtr)
    rw [hL]
  refine ⟨_, sF, pfxR, pfxPad, stackW', hasherW', rHi, rLo, dBytes,
    hBZ.trans (hBComp.trans hBTail),
    by rw [hLF, hLC, hLZ, List.append_assoc], hDBytesLen,
    by rw [← hDByteEq]; exact hSepGlued,
    hasOrderedMmio_append_pfx (a := pfxR) hOrdPad,
    hPfxREq, hRdsPad, hNoOPad, ?_, hPcF, hSpF, calleeRegs_to_forall (hCalF.trans hOwCal), hLayF⟩
  intro hReadMatch
  have hDigLen : (sha512 payload).length = 64 := sha512_length payload
  have hReadCell : ∀ (w : Nat) (hw : w < 8) (j : Nat) (hj : j < 16) (val : BitVec 32),
      MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) val 32 ∈
        [MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) (rHi w) 32,
         MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w)) (rLo w) 32] →
      val = bytesU32LEAt (sha512 payload) (4 * j) := fun w hw j hj val hIn =>
    hReadMatch j hj val (by
      unfold HasMmioEvent; rw [hPfxREq, List.mem_append]; left
      rw [List.mem_reverse, List.mem_flatten]
      exact ⟨_, List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩, hIn⟩)
  have hRHiEq : ∀ w < 8, rHi w = bytesU32LEAt (sha512 payload) (8 * w + 4) := fun w hw => by
    have h4 : 4 * (2 * w + 1) = 8 * w + 4 := by rw [Nat.mul_succ, ← Nat.mul_assoc]
    have h := hReadCell w hw (2 * w + 1)
      (by have h2 := Nat.mul_le_mul_left 2 hw; rw [Nat.mul_succ] at h2
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2)
      (rHi w) (by rw [h4]; exact List.mem_cons_self ..)
    rwa [h4] at h
  have hRLoEq : ∀ w < 8, rLo w = bytesU32LEAt (sha512 payload) (8 * w) := fun w hw => by
    have h4 : 4 * (2 * w) = 8 * w := by rw [← Nat.mul_assoc]
    have h := hReadCell w hw (2 * w) (Nat.mul_lt_mul_of_pos_left hw (by decide)) (rLo w)
      (by rw [h4]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rwa [h4] at h
  have hPfxRMatch : pfxR = (combohashDigestReadEvents (sha512 payload)).reverse := by
    rw [hPfxREq]; unfold combohashDigestReadEvents
    exact congrArg List.reverse (congrArg List.flatten (List.map_congr_left fun w hw => by
      rw [List.mem_range] at hw; rw [hRHiEq w hw, hRLoEq w hw]))
  have hDBytesMatch : dBytes = sha512 payload := by
    apply List.ext_getElem (by simp [dBytes, hDigLen]); intro idx h1 h2
    simp only [dBytes, List.getElem_map, List.getElem_range]
    have h64 : idx < 64 := hDigLen ▸ h2
    have hW : idx / 8 < 8 := Nat.div_lt_of_lt_mul h64
    by_cases hb : idx % 8 < 4
    · simp only [hb, ↓reduceIte, hRLoEq (idx / 8) hW]
      rw [u8_le_of_bytesU32LEAt _ _ _ hb, Nat.div_add_mod idx 8,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    · have hGe4 : 4 ≤ idx % 8 := Nat.le_of_not_lt hb
      have hSub4 : idx % 8 - 4 < 4 :=
        Nat.sub_lt_left_of_lt_add hGe4 (Nat.mod_lt idx (by decide : 0 < 8))
      simp only [hb, ↓reduceIte, hRHiEq (idx / 8) hW]
      rw [u8_le_of_bytesU32LEAt _ _ _ hSub4, Nat.add_assoc, Nat.add_sub_of_le hGe4,
          Nat.div_add_mod idx 8, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
          Option.getD_some]
  have hOutByteEq : Eq ((sha512 payload).At outPtr) =
      (CryptoRegionV2.byte outPtr 64 (fun i => (sha512 payload).getD i 0)).asSep := by
    have hL : (List.range 64).map (fun i => (sha512 payload).getD i 0) = sha512 payload := by
      apply List.ext_getElem (by simp [hDigLen]); intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi2, Option.getD_some]
    change Eq ((sha512 payload).At outPtr) =
      Eq (((List.range 64).map (fun i => (sha512 payload).getD i 0)).At outPtr)
    rw [hL]
  refine ⟨hDBytesMatch, hasOrderedMmio_append_sfx (hPfxRMatch ▸ hasOrderedMmio_rev_self _), ?_, ?_⟩
  · dsimp only [dBytes] at hOutF hDBytesMatch; rwa [hDBytesMatch] at hOutF
  · rw [hDBytesMatch, hOutByteEq] at hSepGlued; exact hSepGlued

/-- **Framed + Read-Address-Refined `Sha512::finalize` (`0x6000_6d02`, `193` insns, `<= std3`):**
Zero-padded specialization of `bao1xBoot0_sha512_finalize_framed_withPad` (1-line corollary). -/
theorem bao1xBoot0_sha512_finalize_framed (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop) (spBase hasherPtr outPtr ra : BitVec 32)
    (stackW outW : Nat → BitVec 32) (payload : List UInt8)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hLive : CombohashDoneLiveness env)
    (hPc : st.mach.pc = pc64 PC_SHA512_FINALIZE)
    (hSp : st.mach.data.regs.get .sp = spBase + 304#32)
    (hA0 : st.mach.data.regs.get .a0 = outPtr) (hA1 : st.mach.data.regs.get .a1 = hasherPtr)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 304)
    (hHAl : hasherPtr.toNat % 4 = 0) (hHSram : InSramSpan hasherPtr 168)
    (hOAl : outPtr.toNat % 4 = 0) (hOSram : InSramSpan outPtr 64)
    (hMem : ((CryptoRegionV2.word spBase 76 stackW).asSep ⋆
      Eq ((sha512HasherStateBytes payload).At hasherPtr) ⋆
      (CryptoRegionV2.word outPtr 16 outW).asSep ⋆ frame) st.mach.data.dmem) :
    ∃ (k : Nat) (st' : MmioState 32) (pfxR pfxPad : List (MmioEvent 32))
      (stackW' hasherW' rHi rLo : Nat → BitVec 32) (dBytes : List UInt8),
      Boot0Steps env k st st' ∧ st'.mmioLog = (pfxR ++ pfxPad) ++ st.mmioLog ∧
      dBytes.length = 64 ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 76 stackW').asSep ⋆
        (CryptoRegionV2.word hasherPtr 42 hasherW').asSep ⋆
        (CryptoRegionV2.byte outPtr 64 (fun i => dBytes.getD i 0)).asSep ⋆ frame) ∧
      HasOrderedMmio (pfxR ++ pfxPad) (combohashBlockStreamWrites ((sha512Pad payload).drop
            (128 * (payload.length / 128)))) ∧
      pfxR = (((List.range 8).map fun w =>
        [MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w + 4)) (rHi w) 32,
         MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (8 * w)) (rLo w)
           32]).flatten).reverse ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfxPad → a = COMBOHASH_SFR_FR) ∧
      MmioEvent.write COMBOHASH_SFR_OPT2 4#32 32 ∉ pfxPad ∧
      ((∀ j < 16, ∀ v,
          HasMmioEvent (pfxR ++ pfxPad)
            (.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) v 32) →
          v = bytesU32LEAt (sha512 payload) (4 * j)) →
        dBytes = sha512 payload ∧
        HasOrderedMmio (pfxR ++ pfxPad) (combohashDigestReadEvents (sha512 payload)) ∧
        MemBytesAt st'.mach.data.dmem outPtr (sha512 payload) ∧
        (st'.mach.data.dmem =⋆
          (CryptoRegionV2.word spBase 76 stackW').asSep ⋆
          (CryptoRegionV2.word hasherPtr 42 hasherW').asSep ⋆
          (CryptoRegionV2.byte outPtr 64 (fun i => (sha512 payload).getD i 0)).asSep ⋆ frame)) ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 304#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem :=
  bao1xBoot0_sha512_finalize_framed_withPad env st frame spBase hasherPtr outPtr ra stackW outW
    payload (List.replicate 4 0) (List.replicate 7 0) List.length_replicate List.length_replicate
    hLayout hLive hPc hSp hA0 hA1 hRa hRaAl hSpAl hSpSram hHAl hHSram hOAl hOSram hMem

/-- **Arbitrary-Padding `Sha512::finalize` (`0x6000_6d02`, `193` insns, `<= std3`):**
On a `168`-byte `bao1x_hal::sha512::Sha512` struct matching
`sha512HasherStateBytesWithPad payload pad1 pad2` for ANY `pad1` (`4` B) and `pad2` (`7` B),
applies FIPS 180-4 SHA-512 padding, feeds the final 1 or 2 padded 128-byte blocks into `COMBOHASH`,
reads back the 64-byte digest in exact `(+4, +0)` order, and writes all 64 bytes to `outPtr`. -/
theorem bao1xBoot0_sha512_finalize_correct_withPad (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop) (spBase hasherPtr outPtr ra : BitVec 32)
    (stackW outW : Nat → BitVec 32) (payload pad1 pad2 : List UInt8)
    (hp1 : pad1.length = 4) (hp2 : pad2.length = 7)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hLive : CombohashDoneLiveness env)
    (hPc : st.mach.pc = pc64 PC_SHA512_FINALIZE)
    (hSp : st.mach.data.regs.get .sp = spBase + 304#32)
    (hA0 : st.mach.data.regs.get .a0 = outPtr) (hA1 : st.mach.data.regs.get .a1 = hasherPtr)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 304)
    (hHAl : hasherPtr.toNat % 4 = 0) (hHSram : InSramSpan hasherPtr 168)
    (hOAl : outPtr.toNat % 4 = 0) (hOSram : InSramSpan outPtr 64)
    (hMem : ((CryptoRegionV2.word spBase 76 stackW).asSep ⋆
      Eq ((sha512HasherStateBytesWithPad payload pad1 pad2).At hasherPtr) ⋆
      (CryptoRegionV2.word outPtr 16 outW).asSep ⋆ frame) st.mach.data.dmem) :
    ∃ (k : Nat) (st' : MmioState 32) (pfx : List (MmioEvent 32)),
      Boot0Steps env k st st' ∧ st'.mmioLog = pfx ++ st.mmioLog ∧
      HasOrderedMmio pfx (combohashBlockStreamWrites ((sha512Pad payload).drop
            (128 * (payload.length / 128)))) ∧
      ((∀ j < 16, ∀ v,
          HasMmioEvent pfx (.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) v 32) →
          v = bytesU32LEAt (sha512 payload) (4 * j)) →
        HasOrderedMmio pfx (combohashDigestReadEvents (sha512 payload)) ∧
        MemBytesAt st'.mach.data.dmem outPtr (sha512 payload)) ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 304#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem := by
  obtain ⟨k, st', pfxR, pfxPad, _, _, _, _, _, hB, hL, _, _, hOrd, _, _, _, hDig,
    hPc', hSp', hCal, hLay⟩ :=
    bao1xBoot0_sha512_finalize_framed_withPad env st frame spBase hasherPtr outPtr ra stackW outW
      payload pad1 pad2 hp1 hp2
      hLayout hLive hPc hSp hA0 hA1 hRa hRaAl hSpAl hSpSram hHAl hHSram hOAl hOSram hMem
  exact ⟨k, st', pfxR ++ pfxPad, hB, hL, hOrd, fun h => let ⟨_, h1, h2, _⟩ := hDig h; ⟨h1, h2⟩,
    hPc', hSp', hCal, hLay⟩

/-- **HEADLINE 3 — `Sha512::finalize` (`0x6000_6d02`, `193` insns, `<= std3`):**
On a `168`-byte `bao1x_hal::sha512::Sha512` struct matching `sha512HasherStateBytes payload`,
applies FIPS 180-4 SHA-512 padding, feeds the final 1 or 2 padded 128-byte blocks into `COMBOHASH`,
reads back the 64-byte digest in exact `(+4, +0)` order (`combohashDigestReadEvents`), and writes
all 64 bytes to `outPtr`, proving `MemBytesAt st'.mach.data.dmem outPtr (sha512 payload)` whenever
M0 digest reads match `bytesU32LEAt (sha512 payload) (4 * j)`. -/
theorem bao1xBoot0_sha512_finalize_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop) (spBase hasherPtr outPtr ra : BitVec 32)
    (stackW outW : Nat → BitVec 32) (payload : List UInt8)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hLive : CombohashDoneLiveness env)
    (hPc : st.mach.pc = pc64 PC_SHA512_FINALIZE)
    (hSp : st.mach.data.regs.get .sp = spBase + 304#32)
    (hA0 : st.mach.data.regs.get .a0 = outPtr) (hA1 : st.mach.data.regs.get .a1 = hasherPtr)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 304)
    (hHAl : hasherPtr.toNat % 4 = 0) (hHSram : InSramSpan hasherPtr 168)
    (hOAl : outPtr.toNat % 4 = 0) (hOSram : InSramSpan outPtr 64)
    (hMem : ((CryptoRegionV2.word spBase 76 stackW).asSep ⋆
      Eq ((sha512HasherStateBytes payload).At hasherPtr) ⋆
      (CryptoRegionV2.word outPtr 16 outW).asSep ⋆ frame) st.mach.data.dmem) :
    ∃ (k : Nat) (st' : MmioState 32) (pfx : List (MmioEvent 32)),
      Boot0Steps env k st st' ∧ st'.mmioLog = pfx ++ st.mmioLog ∧
      HasOrderedMmio pfx (combohashBlockStreamWrites ((sha512Pad payload).drop
            (128 * (payload.length / 128)))) ∧
      ((∀ j < 16, ∀ v,
          HasMmioEvent pfx (.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) v 32) →
          v = bytesU32LEAt (sha512 payload) (4 * j)) →
        HasOrderedMmio pfx (combohashDigestReadEvents (sha512 payload)) ∧
        MemBytesAt st'.mach.data.dmem outPtr (sha512 payload)) ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 304#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem := by
  obtain ⟨k, st', pfxR, pfxPad, _, _, _, _, _, hB, hL, _, _, hOrd, _, _, _, hDig,
    hPc', hSp', hCal, hLay⟩ :=
    bao1xBoot0_sha512_finalize_framed env st frame spBase hasherPtr outPtr ra stackW outW payload
      hLayout hLive hPc hSp hA0 hA1 hRa hRaAl hSpAl hSpSram hHAl hHSram hOAl hOSram hMem
  exact ⟨k, st', pfxR ++ pfxPad, hB, hL, hOrd, fun h => let ⟨_, h1, h2, _⟩ := hDig h; ⟨h1, h2⟩,
    hPc', hSp', hCal, hLay⟩

/-! ## 6. Headline 4: Zero-Hypothesis Concrete Non-Vacuity Witness & Axiom Guards -/

private noncomputable def combohashOracleEnv (payload : List UInt8) : MmioEnv 32 where
  mmioRead _ addr w :=
    if addr == COMBOHASH_SFR_FR then BitVec.ofNat w 1
    else if (HW_SEG_LKEY_MEM + 0x600#32).toNat ≤ addr.toNat &&
            addr.toNat < (HW_SEG_LKEY_MEM + 0x600#32).toNat + 64 then
      BitVec.ofNat w (bytesU32LEAt (sha512 payload) (addr.toNat - (HW_SEG_LKEY_MEM +
            0x600#32).toNat)).toNat
    else BitVec.ofNat w 0
  extMip _ := 0#32

private theorem combohashOracleEnv_live (payload : List UInt8) :
    CombohashDoneLiveness (combohashOracleEnv payload) := fun _ =>
      ⟨0, by simp [combohashOracleEnv, COMBOHASH_SFR_FR]⟩

private theorem combohashOracleEnv_digest_read (payload : List UInt8) (t j : Nat) (hj : j < 16) :
    (combohashOracleEnv payload).mmioRead t
      (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) 32 =
      bytesU32LEAt (sha512 payload) (4 * j) := by
  have hBaseLt : (HW_SEG_LKEY_MEM + 0x600#32).toNat + 64 < 2 ^ 32 := by decide
  have hDisjFr : (HW_SEG_LKEY_MEM + 0x600#32).toNat + 64 ≤ COMBOHASH_SFR_FR.toNat ∨
      COMBOHASH_SFR_FR.toNat < (HW_SEG_LKEY_MEM + 0x600#32).toNat := by decide
  have h4jLt : 4 * j < 64 := Nat.mul_lt_mul_of_pos_left hj (by decide)
  have h4j32 : 4 * j < 2 ^ 32 := Nat.lt_trans h4jLt (by decide)
  have hSumLt : (HW_SEG_LKEY_MEM + 0x600#32).toNat + 4 * j < 2 ^ 32 :=
    Nat.lt_trans (Nat.add_lt_add_left h4jLt _) hBaseLt
  have hAdd : (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)).toNat =
      (HW_SEG_LKEY_MEM + 0x600#32).toNat + 4 * j := by
    rw [bv32_add_toNat_noWrap _ _ (by rw [bv32_ofNat_toNat_lt _ h4j32]; exact hSumLt),
      bv32_ofNat_toNat_lt _ h4j32]
  have hNe : (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j) == COMBOHASH_SFR_FR) = false :=
    beq_false_of_ne fun heq => by
      have hT := hAdd ▸ congrArg BitVec.toNat heq
      rcases hDisjFr with h | h
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h4jLt _) h) hT
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)) hT
  have hIn : ((HW_SEG_LKEY_MEM + 0x600#32).toNat ≤ (HW_SEG_LKEY_MEM + 0x600#32).toNat + 4 * j &&
      (HW_SEG_LKEY_MEM + 0x600#32).toNat + 4 * j < (HW_SEG_LKEY_MEM + 0x600#32).toNat + 64) =
      true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h4jLt _⟩
  unfold combohashOracleEnv; dsimp only
  simp only [hNe, Bool.false_eq_true, ↓reduceIte, hAdd, hIn, Nat.add_sub_cancel_left,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem evalEffectsMmio_read_sound {env : MmioEnv 32} {priv : PrivMode}
    {orig : MachineState 32} {tick uCause : Nat} {addr val : BitVec 32}
    (hEnv : ∀ t, env.mmioRead t addr 32 = val) {e : Kraken.RISCV.Effects 32} {log : List
      (MmioEvent 32)}
    {s' : MachineState 32} {log' : List (MmioEvent 32)}
    (h : evalEffectsMmio priv env orig tick log e uCause = some (s', log'))
    (hLog : ∀ v, MmioEvent.read addr v 32 ∈ log → v = val) :
    ∀ v, MmioEvent.read addr v 32 ∈ log' → v = val := by
  induction e generalizing log with
  | done _ => injection h with hp; injection hp with _ h2; exact h2 ▸ hLog
  | require_read_access _ _ ih | require_write_access _ _ ih
    | require_exec_access _ _ ih => exact ih () h hLog
  | nonmem_load _ a bytes _ ih =>
      refine ih _ _ h fun v hv => ?_; rcases List.mem_cons.mp hv with heq | hmem
      · injection heq with ha hv' hb
        have h4 : bytes = 4 := by omega
        subst h4; subst ha; subst hv'
        rw [hEnv tick]; exact BitVec.setWidth_eq _
      · exact hLog v hmem
  | nonmem_store _ _ _ _ ih =>
      refine ih _ h fun v hv => ?_; rcases List.mem_cons.mp hv with heq | hmem
      · cases heq
      · exact hLog v hmem
  | unimplemented _ =>
      cases priv with
      | U => cases h
      | M =>
        dsimp only [evalEffectsMmio] at h
        split at h
        · cases h
        · injection h with hp; injection hp with _ h2; exact h2 ▸ hLog
  | gp_unaligned _ _ =>
      cases priv with
      | U => cases h
      | M => injection h with hp; injection hp with _ h2; exact h2 ▸ hLog
  | divide_error | unaligned_sp _ | nonmem_rmw _ _ _ _ _ _ | undefined => cases h

private theorem mmioByteSteps_read_sound {img : ByteArray} {baseAddr : BitVec 32}
    {env : MmioEnv 32} {addr val : BitVec 32} (hEnv : ∀ t, env.mmioRead t addr 32 = val) :
    ∀ {k : Nat} {st st' : MmioState 32}, MmioByteSteps .rv32imacM img baseAddr env k st st' →
      (∀ v, MmioEvent.read addr v 32 ∈ st.mmioLog → v = val) →
      ∀ v, MmioEvent.read addr v 32 ∈ st'.mmioLog → v = val
  | 0, _, _, .refl _, hLog => hLog
  | _ + 1, _, _, .step h1 hr, hLog => by
      rcases h1 with ⟨_, hm⟩; dsimp only at hm
      split at hm
      · rename_i res heq; exact mmioByteSteps_read_sound hEnv hr
          (hm ▸ evalEffectsMmio_read_sound hEnv heq hLog)
      · exact False.elim hm

private theorem loadBytes_of_get? (m : Mem 32) (a : BitVec 32) (bs : List UInt8)
    (hAt : ∀ (i : Nat) (hi : i < bs.length), m.get? (a + BitVec.ofNat 32 i) = some (bs[i]'hi)) :
    Mem.loadBytes m a bs.length = some bs := by
  have hAux : ∀ (k : Nat) (_ : k ≤ bs.length),
      ((List.range k).map fun i => m.get? (a + BitVec.ofNat 32 i)).mapM id = some (bs.take k) :=
        fun k => by
    induction k with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hLt : n < bs.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn
      rw [List.range_succ, List.map_append, List.map_singleton, List.mapM_append,
          ih (Nat.le_of_succ_le hn)]
      simp only [List.mapM_cons, List.mapM_nil, id_eq, hAt n hLt, Option.pure_def,
        List.take_succ_eq_append_getElem hLt]; rfl
  rw [LeanQbe.T.mem_loadBytes_def, hAux bs.length (Nat.le_refl _), List.take_length]

private noncomputable def chRomBytesList : List UInt8 :=
  List.ofFn fun i : Fin bao1xBoot0Size => boot0ByteAt i.val
private noncomputable def chRomGap : List UInt8 :=
  chRomBytesList ++ List.replicate (0x100_0000 - bao1xBoot0Size) 0
private noncomputable def mkCombohashDmem (sramBytes : List UInt8) : Mem 32 :=
  (chRomGap ++ sramBytes).At BOOT0_START
private theorem chRomBytesList_len : chRomBytesList.length = 93296 := by
  unfold chRomBytesList; rw [List.length_ofFn]; rfl
private theorem chRomGap_len : chRomGap.length = 0x100_0000 := by
  unfold chRomGap; have hS : bao1xBoot0Size = 93296 := rfl
  rw [List.length_append, List.length_replicate, chRomBytesList_len, hS]

private theorem mkCombohashDmem_sep (sramBytes : List UInt8) (hLen : sramBytes.length ≤ 0x20_0000) :
    (Eq (sramBytes.At SRAM_BASE) ⋆ Eq (chRomGap.At BOOT0_START)) (mkCombohashDmem sramBytes) := by
  have hEq : Eq ((chRomGap ++ sramBytes).At BOOT0_START) =
      Eq (chRomGap.At BOOT0_START) ⋆ Eq (sramBytes.At SRAM_BASE) := by
    rw [Mem.At_append_sep chRomGap sramBytes BOOT0_START
        (by rw [chRomGap_len]; exact Nat.le_trans (Nat.add_le_add_left hLen _) (by decide)),
      chRomGap_len, show BOOT0_START + BitVec.ofNat 32 0x100_0000 = SRAM_BASE by decide]
  have hSelf : Eq ((chRomGap ++ sramBytes).At BOOT0_START) (mkCombohashDmem sramBytes) := rfl
  rw [hEq, Std.ExtHashMap.sep_comm] at hSelf; exact hSelf

private theorem mkCombohashDmem_layout (sramBytes : List UInt8)
    (hLen : sramBytes.length ≤ 0x20_0000) : Bao1xMmioMemLayout (mkCombohashDmem sramBytes) := by
  have hRomLen : chRomBytesList.length = 93296 := chRomBytesList_len
  have hSz : bao1xBoot0Size = 93296 := rfl
  have hBoot0 : BOOT0_START.toNat = 0x6000_0000 := by decide
  have hTotLen : (chRomGap ++ sramBytes).length = 0x100_0000 + sramBytes.length := by
    rw [List.length_append, chRomGap_len]
  have hTotLe : (chRomGap ++ sramBytes).length ≤ 0x120_0000 :=
    hTotLen ▸ Nat.add_le_add_left hLen 0x100_0000
  have hTot32 : (chRomGap ++ sramBytes).length ≤ 2 ^ 32 := Nat.le_trans hTotLe (by decide)
  have hRomGet : ∀ off < bao1xBoot0Size, (mkCombohashDmem sramBytes).get?
      (BOOT0_START + BitVec.ofNat 32 off) = some (boot0ByteAt off) := fun off hOff => by
    have hOffGap : off < 0x100_0000 := Nat.lt_trans (hSz ▸ hOff) (by decide)
    unfold mkCombohashDmem
    rw [get?_At_idx (chRomGap ++ sramBytes) BOOT0_START off
        (Nat.lt_trans hOffGap (by decide)) hTot32,
      List.getElem?_append_left (chRomGap_len.symm ▸ hOffGap)]
    unfold chRomGap; rw [List.getElem?_append_left (hRomLen.symm ▸ hSz ▸ hOff),
      List.getElem?_eq_getElem (hRomLen.symm ▸ hSz ▸ hOff)]
    unfold chRomBytesList; exact congrArg some (List.getElem_ofFn _)
  have hLoadBytes := loadBytes_of_get? (mkCombohashDmem sramBytes)
  have hAp : ∀ {m : Nat} (x : BitVec 8) (y : BitVec m),
      (x ++ y).toNat = x.toNat * 2 ^ m + y.toNat := fun {m} x y => by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq]; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_or, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ y.isLt, Nat.testBit_two_pow_mul]
    by_cases hk : k < m
    · simp only [hk, ↓reduceIte, Nat.not_le.mpr hk, decide_false, Bool.false_and, Bool.false_or]
    · have hGe : m ≤ k := Nat.le_of_not_lt hk
      simp only [hk, ↓reduceIte, hGe, decide_true, Bool.true_and,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) hGe)),
        Bool.or_false]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro addr hApAp wBytes hw
    have hNotM2 : addr.toNat < 0x6000_0000 ∨ 0x8000_0000 ≤ addr.toNat := by
      have hHi4 : addr.extractLsb' 28 4 = 0x4#4 ∨ addr.extractLsb' 28 4 = 0x5#4 ∨
          addr.extractLsb' 28 4 = 0xE#4 := by
        unfold boot0Aperture at hApAp; dsimp only at hApAp
        rcases hApAp with h | h <;> split at h
        · rename_i hc; simp only [Bool.or_eq_true, beq_iff_eq] at hc
          rcases hc with hc | hc; exact Or.inl hc; exact Or.inr (Or.inl hc)
        · split at h <;> first | cases h | (split at h <;> cases h)
        · cases h
        · split at h
          · rename_i hc; exact Or.inr (Or.inr (beq_iff_eq.mp hc))
          · split at h <;> cases h
      have hDiv : (addr.extractLsb' 28 4).toNat = (addr.toNat >>> 28) % 16 :=
        BitVec.extractLsb'_toNat 28 4 addr
      have hDivLt16 : addr.toNat / 268435456 < 16 :=
        Nat.div_lt_of_lt_mul (show addr.toNat < 268435456 * 16 from addr.isLt)
      have hMod : addr.toNat / 268435456 % 16 = addr.toNat / 268435456 := Nat.mod_eq_of_lt hDivLt16
      have hDM := Nat.div_add_mod addr.toNat 268435456
      have hMLt := Nat.mod_lt addr.toNat (by decide : 0 < 268435456)
      rcases hHi4 with h | h | h
      · have hN := congrArg BitVec.toNat h; rw [hDiv, Nat.shiftRight_eq_div_pow] at hN
        simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hN; rw [hMod] at hN
        rw [hN] at hDM
        exact Or.inl (hDM ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hMLt _) (by decide))
      · have hN := congrArg BitVec.toNat h; rw [hDiv, Nat.shiftRight_eq_div_pow] at hN
        simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hN; rw [hMod] at hN
        rw [hN] at hDM
        exact Or.inl (hDM ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hMLt _) (by decide))
      · have hN := congrArg BitVec.toNat h; rw [hDiv, Nat.shiftRight_eq_div_pow] at hN
        simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hN; rw [hMod] at hN
        rw [hN] at hDM; exact Or.inr (hDM ▸ Nat.le_trans (by decide) (Nat.le_add_right _ _))
    have hNone : (mkCombohashDmem sramBytes).get? addr = none := by
      unfold mkCombohashDmem; rw [Std.ExtHashMap.get?_eq_getElem?, get?_At _ _ _ hTot32]
      apply List.getElem?_eq_none; rw [BitVec.toNat_sub, hBoot0]
      rcases hNotM2 with hLo | hHi
      · have hSum : 2 ^ 32 - 0x6000_0000 + addr.toNat < 2 ^ 32 :=
          Nat.add_lt_add_left hLo (2 ^ 32 - 0x6000_0000)
        rw [Nat.mod_eq_of_lt hSum]
        exact Nat.le_trans hTotLe (Nat.le_trans (by decide) (Nat.le_add_right _ _))
      · have hGe6 : 0x6000_0000 ≤ addr.toNat := Nat.le_trans (by decide) hHi
        have hSum : 2 ^ 32 - 0x6000_0000 + addr.toNat = 2 ^ 32 + (addr.toNat - 0x6000_0000) := by
          rw [← Nat.sub_add_comm (by decide : 0x6000_0000 ≤ 2 ^ 32), Nat.add_sub_assoc hGe6]
        have hSubLt : addr.toNat - 0x6000_0000 < 2 ^ 32 :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) addr.isLt
        rw [hSum, Nat.add_mod_left, Nat.mod_eq_of_lt hSubLt]
        exact Nat.le_trans hTotLe (Nat.le_trans (by decide : 0x120_0000 ≤ 0x8000_0000 - 0x6000_0000)
          (Nat.sub_le_sub_right hHi 0x6000_0000))
    cases wBytes with
    | zero => exact absurd hw (by decide)
    | succ k =>
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, List.range_succ_eq_map]
      simp only [List.map_cons, BitVec.add_zero, hNone, List.mapM_cons, id_eq, Option.bind_eq_bind]
      rfl
  · intro off hOff
    have hB := hLoadBytes (BOOT0_START + BitVec.ofNat 32 off) [boot0ByteAt off] fun i hi => by
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0; simpa using hRomGet off hOff
    dsimp only [List.length_cons, List.length_nil] at hB
    rw [LeanQbe.T.mem_loadInt_def, hB]; simp [Int.ofBytes]
  · intro off hOff
    have hB := hLoadBytes (BOOT0_START + BitVec.ofNat 32 off)
      [boot0ByteAt off, boot0ByteAt (off + 1)] fun i hi => by
      have hLt : i < 2 := hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      match i, hLt with
      | 0, _ => exact hRomGet off (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hOff)
      | 1, _ =>
        exact hRomGet (off + 1) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) off) hOff)
    dsimp only [List.length_cons, List.length_nil] at hB; rw [LeanQbe.T.mem_loadInt_def, hB]
    simp only [Option.map_some, Option.some.injEq, Int.ofBytes, List.foldr_cons, List.foldr_nil,
      Int.zero_mul, Int.zero_add, boot0U16At, hAp, Int.natCast_add, Int.natCast_mul]
    rfl
  · intro off hOff
    have hB := hLoadBytes (BOOT0_START + BitVec.ofNat 32 off) [boot0ByteAt off,
      boot0ByteAt (off + 1), boot0ByteAt (off + 2), boot0ByteAt (off + 3)] fun i hi => by
      have hLt : i < 4 := hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hG : ∀ k < 4, (mkCombohashDmem sramBytes).get?
          (BOOT0_START + BitVec.ofNat 32 (off + k)) = some (boot0ByteAt (off + k)) := fun k hk =>
        hRomGet (off + k) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) hOff)
      match i, hLt with
      | 0, _ => exact hG 0 (by decide)
      | 1, _ => exact hG 1 (by decide)
      | 2, _ => exact hG 2 (by decide)
      | 3, _ => exact hG 3 (by decide)
    dsimp only [List.length_cons, List.length_nil] at hB; rw [LeanQbe.T.mem_loadInt_def, hB]
    simp only [Option.map_some, Option.some.injEq, Int.ofBytes, List.foldr_cons, List.foldr_nil,
      Int.zero_mul, Int.zero_add, boot0U32At, hAp, Int.natCast_add, Int.natCast_mul]
    rw [show ((2 ^ 8 : Nat) : Int) = 256 from rfl,
        show ((2 ^ 16 : Nat) : Int) = 256 * 256 by decide,
        show ((2 ^ 24 : Nat) : Int) = 256 * (256 * 256) by decide,
        Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    simp only [Int.add_assoc]; rfl

/-- **HEADLINE 4 — Zero-Hypothesis Concrete Non-Vacuity Witness for All 3 Drivers (`<= std3`):**
Instantiates SHA-256 1-block, SHA-512 5-block (`4 + 1` greedy burst), and `Sha512::finalize` on both
1-block (`"abc"`) and 2-block (`115`-byte) payloads with zero assumptions. -/
theorem bao1xBoot0_combohash_drivers_nonvacuous :
    let blk256 := List.replicate 64 (0x61 : UInt8); let msg512 := List.replicate 640 (0x42 : UInt8)
    let pay1 : List UInt8 := [0x61, 0x62, 0x63]
    let pay2 : List UInt8 := List.replicate 115 (0x42 : UInt8)
    (∃ env st k st' pfx, CombohashDoneLiveness env ∧ Boot0Steps env k st st' ∧
      st'.mmioLog = pfx ++ st.mmioLog ∧ HasOrderedMmio pfx (combohashSha256BlockWrites blk256) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem) ∧
    (∃ env st k st' pfx, CombohashDoneLiveness env ∧ Boot0Steps env k st st' ∧
      st'.mmioLog = pfx ++ st.mmioLog ∧ HasOrderedMmio pfx (combohashPrefixWrites msg512) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem) ∧
    (∃ env st k st' pfx, CombohashDoneLiveness env ∧ Boot0Steps env k st st' ∧
      st'.mmioLog = pfx ++ st.mmioLog ∧ HasOrderedMmio pfx
        (combohashBlockStreamWrites ((sha512Pad pay1).drop 0)) ∧
      HasOrderedMmio pfx (combohashDigestReadEvents (sha512 pay1)) ∧
      MemBytesAt st'.mach.data.dmem (SRAM_BASE + 472#32) (sha512 pay1) ∧
        Bao1xMmioMemLayout st'.mach.data.dmem) ∧
    (∃ env st k st' pfx, CombohashDoneLiveness env ∧ Boot0Steps env k st st' ∧
      st'.mmioLog = pfx ++ st.mmioLog ∧ HasOrderedMmio pfx
        (combohashBlockStreamWrites ((sha512Pad pay2).drop 0)) ∧
      HasOrderedMmio pfx (combohashDigestReadEvents (sha512 pay2)) ∧
      MemBytesAt st'.mach.data.dmem (SRAM_BASE + 472#32) (sha512 pay2) ∧
        Bao1xMmioMemLayout st'.mach.data.dmem) := by
  intro blk256 msg512 pay1 pay2
  have hFinInst : ∀ (pay : List UInt8), pay.length < 128 →
      ∃ env st k st' pfx, CombohashDoneLiveness env ∧ Boot0Steps env k st st' ∧
        st'.mmioLog = pfx ++ st.mmioLog ∧
        HasOrderedMmio pfx (combohashBlockStreamWrites ((sha512Pad pay).drop 0)) ∧
        HasOrderedMmio pfx (combohashDigestReadEvents (sha512 pay)) ∧
        MemBytesAt st'.mach.data.dmem (SRAM_BASE + 472#32) (sha512 pay) ∧
          Bao1xMmioMemLayout st'.mach.data.dmem := fun pay hLt => by
    let env := combohashOracleEnv pay; let stB := List.replicate 304 (0 : UInt8)
    let hB := sha512HasherStateBytes pay; let oB := List.replicate 64 (0 : UInt8)
    have hStLen : stB.length = 304 := List.length_replicate
    have hOBLen : oB.length = 64 := List.length_replicate
    have hHBLen : hB.length = 168 :=
      sha512HasherStateBytesWithPad_length pay (List.replicate 4 0) (List.replicate 7 0)
        List.length_replicate List.length_replicate
    let sram := stB ++ hB ++ oB
    have hSramLen : sram.length = 536 := by dsimp only [sram]; rw [List.length_append,
                                             List.length_append, hStLen, hHBLen, hOBLen]
    let rf := (((({} : RegFile 32).set .sp (SRAM_BASE + 304#32)).set .a0 (SRAM_BASE + 472#32)).set
        .a1 (SRAM_BASE + 304#32)).set .ra 0x6000_0000#32
    let st0 : MmioState 32 := { mach := ⟨{ regs := rf, dmem := mkCombohashDmem sram, csrs := {} },
        pc64 PC_SHA512_FINALIZE⟩, mmioLog := [], tick := 0 }
    have hMem0 : ((CryptoRegionV2.word SRAM_BASE 76 (fun j => bytesU32LEAt stB (4 * j))).asSep ⋆
        Eq (hB.At (SRAM_BASE + 304#32)) ⋆
        (CryptoRegionV2.word (SRAM_BASE + 472#32) 16 (fun j => bytesU32LEAt oB (4 * j))).asSep ⋆
          Eq (chRomGap.At BOOT0_START)) st0.mach.data.dmem := by
      have hSep := mkCombohashDmem_sep sram (hSramLen.symm ▸ by decide)
      have hSp : Eq (sram.At SRAM_BASE) = Eq (stB.At SRAM_BASE) ⋆ Eq (hB.At (SRAM_BASE + 304#32)) ⋆
        Eq (oB.At (SRAM_BASE + 472#32)) := by
        dsimp only [sram]; rw [Mem.At_append_sep (stB ++ hB) oB SRAM_BASE
            (by rw [List.length_append, hStLen, hHBLen, hOBLen]; decide),
          Mem.At_append_sep stB hB SRAM_BASE (by rw [hStLen, hHBLen]; decide), List.length_append,
            hStLen, hHBLen]
      rw [hSp, ← wordRegionV2_bytesU32LEAt SRAM_BASE 76 stB hStLen,
          ← wordRegionV2_bytesU32LEAt (SRAM_BASE + 472#32) 16 oB hOBLen] at hSep
      exact hSep
    obtain ⟨k, st', pfx, hSteps, hLog, hOrdW, hDig, _, _, _, hLay'⟩ :=
      bao1xBoot0_sha512_finalize_correct env st0 (Eq (chRomGap.At BOOT0_START)) SRAM_BASE
        (SRAM_BASE + 304#32) (SRAM_BASE + 472#32) 0x6000_0000#32
        (fun j => bytesU32LEAt stB (4 * j)) (fun j => bytesU32LEAt oB (4 * j)) pay
        (mkCombohashDmem_layout sram (hSramLen.symm ▸ by decide)) (combohashOracleEnv_live pay)
        rfl rfl rfl rfl rfl (by decide)
        (by decide) ⟨by decide, by decide⟩ (by decide) ⟨by decide, by decide⟩ (by decide)
          ⟨by decide, by decide⟩ hMem0
    obtain ⟨hOrdR, hOut⟩ := hDig fun j hj v hv =>
      mmioByteSteps_read_sound (fun t => combohashOracleEnv_digest_read pay t j hj) hSteps
        (fun _ h => by cases h) v (by rw [hLog]; exact List.mem_append_left _ hv)
    rw [show 128 * (pay.length / 128) = 0 by rw [Nat.div_eq_of_lt hLt, Nat.mul_zero]] at hOrdW
    exact ⟨env, st0, k, st', pfx, combohashOracleEnv_live pay, hSteps, hLog, hOrdW, hOrdR, hOut,
        hLay'⟩
  have hSep2 : ∀ (nW : Nat) (bs : List UInt8), 4 * nW + bs.length ≤ 0x20_0000 →
      let stB := List.replicate (4 * nW) (0 : UInt8)
      ((CryptoRegionV2.word SRAM_BASE nW (fun j => bytesU32LEAt stB (4 * j))).asSep ⋆
        Eq (bs.At (SRAM_BASE + BitVec.ofNat 32 (4 * nW))) ⋆
        Eq (chRomGap.At BOOT0_START)) (mkCombohashDmem (stB ++ bs)) := fun nW bs hBnd => by
    intro stB; have hSt : stB.length = 4 * nW := List.length_replicate
    have hSep := mkCombohashDmem_sep (stB ++ bs) (by rw [List.length_append, hSt]; exact hBnd)
    rw [Mem.At_append_sep stB bs SRAM_BASE
        (by rw [hSt]; exact Nat.le_trans hBnd (by decide)), hSt,
      ← wordRegionV2_bytesU32LEAt SRAM_BASE nW stB hSt] at hSep; exact hSep
  refine ⟨?_, ?_, hFinInst pay1 (by decide), hFinInst pay2 (by rw [List.length_replicate]; decide)⟩
  · let stB := List.replicate 32 (0 : UInt8); let sram := stB ++ blk256
    let rf := (((({} : RegFile 32).set .sp (SRAM_BASE + 32#32)).set .a0 HW_COMBOHASH_BASE).set .a1
      (SRAM_BASE + 32#32)).set .ra 0x6000_0000#32
    let st0 : MmioState 32 :=
      { mach := ⟨{ regs := rf, dmem := mkCombohashDmem sram, csrs := {} },
          pc64 PC_SHA256_COMPRESS_BLOCK⟩, mmioLog := [], tick := 0 }
    obtain ⟨k, st', _, pfx, _, hSteps, hLog, hOrd, _, _, _, _, _, _, hLay', _⟩ :=
      bao1xBoot0_combohash_sha256_compress_block_correct (combohashOracleEnv []) st0
        (Eq (chRomGap.At BOOT0_START)) SRAM_BASE (SRAM_BASE + 32#32) 0x6000_0000#32
        (fun j => bytesU32LEAt stB (4 * j)) blk256
        (mkCombohashDmem_layout sram (by
          simp only [sram, stB, blk256, List.length_append, List.length_replicate]; decide))
        (combohashOracleEnv_live []) rfl rfl rfl rfl rfl (by decide) (by decide)
        ⟨by decide, by decide⟩ (by decide) (by decide) List.length_replicate
        (hSep2 8 blk256 (by simp only [blk256, List.length_replicate]; decide))
    exact ⟨combohashOracleEnv [], st0, k, st', pfx, combohashOracleEnv_live [], hSteps, hLog, hOrd,
      hLay'⟩
  · let stB := List.replicate 64 (0 : UInt8); let sram := stB ++ msg512
    let rf := ((((({} : RegFile 32).set .sp (SRAM_BASE + 64#32)).set .a0 HW_COMBOHASH_BASE).set .a1
      (SRAM_BASE + 64#32)).set .a2 5#32).set .ra 0x6000_0000#32
    let st0 : MmioState 32 :=
      { mach := ⟨{ regs := rf, dmem := mkCombohashDmem sram, csrs := {} },
          pc64 PC_SHA512_COMPRESS_BLOCKS⟩, mmioLog := [], tick := 0 }
    obtain ⟨k, st', _, pfx, hSteps, hLog, hOrd, _, _, _, hLay', _⟩ :=
      bao1xBoot0_combohash_sha512_compress_blocks_correct (combohashOracleEnv []) st0
        (Eq (chRomGap.At BOOT0_START)) SRAM_BASE (SRAM_BASE + 64#32) 0x6000_0000#32 5
        (fun j => bytesU32LEAt stB (4 * j)) msg512
        (mkCombohashDmem_layout sram (by
          simp only [sram, stB, msg512, List.length_append, List.length_replicate]; decide))
        (combohashOracleEnv_live []) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
        ⟨by decide, by decide⟩ (by decide) (by decide) List.length_replicate
        (hSep2 16 msg512 (by simp only [msg512, List.length_replicate]; decide))
    exact ⟨combohashOracleEnv [], st0, k, st', pfx, combohashOracleEnv_live [], hSteps, hLog, hOrd,
      hLay'⟩

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_combohash_sha256_compress_block_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_combohash_sha256_compress_block_correct

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_combohash_sha512_compress_blocks_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_combohash_sha512_compress_blocks_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_sha512_finalize_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_sha512_finalize_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_combohash_drivers_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_combohash_drivers_nonvacuous

end -- public section
end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
