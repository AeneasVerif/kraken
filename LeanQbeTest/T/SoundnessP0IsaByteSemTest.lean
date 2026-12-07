module

import LeanQbeTest.T.Common.SoundnessP0X64
import LeanQbeTest.T.Common.SoundnessP0Arm64
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Dual-Arch P0 ISA `byteSem` & ELF Soundness Regression Leaf Test (`SoundnessP0IsaByteSemTest`)

M6 private-import leaf test (`rdeps == 0`, `<= std3`) checking every Shard 2 fix in `SOUND-P0-6`:
- `S2-01`..`S2-03` & x86-64 `S2-11` (`LeanQbeTest.T.Common.SoundnessP0X64`)
- `S2-04`, `S2-05`, `S2-08`..`S2-10` & AArch64 `S2-11` (`LeanQbeTest.T.Common.SoundnessP0Arm64`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessP0IsaByteSemTest

open LeanQbeTest.T.Common.SoundnessP0X64
open LeanQbeTest.T.Common.SoundnessP0Arm64

/-! ## Axiom Audits (`<= std3`) Across All `S2-01..S2-05` & `S2-08..S2-11` Witnesses -/

#assert_std3 s2_01_imul3_reg_preserves_o1
#assert_std3 s2_01_imul3_mem_preserves_o1
#assert_std3 s2_01_imul3_reg_stepB_computes_o1_mul_imm

#assert_std3 s2_02_rejects_illegal_lock
#assert_std3 s2_02_rejects_asz_0x67
#assert_std3 s2_02_rejects_fs_seg
#assert_std3 s2_02_rejects_gs_seg
#assert_std3 s2_02_rejects_spurious_rep
#assert_std3 s2_02_accepts_valid_f3_popcnt
#assert_std3 s2_02_stepB_faults_on_lock

#assert_std3 s2_03_rejects_66_ret
#assert_std3 s2_03_rejects_66_jmp_mem
#assert_std3 s2_03_rejects_66_call_mem
#assert_std3 s2_03_rejects_66_rexw_push
#assert_std3 s2_03_rejects_66_push
#assert_std3 s2_03_rejects_66_f3_adox
#assert_std3 s2_03_rejects_66_bswap16
#assert_std3 s2_03_stepB_faults_on_66_ret
#assert_std3 s2_03_accepts_valid_ret
#assert_std3 s2_03_accepts_valid_push
#assert_std3 s2_03_accepts_valid_nop2
#assert_std3 s2_03_accepts_valid_bswap64

#assert_std3 s2_04_unaligned_base_faults
#assert_std3 s2_04_unaligned_pc_in_aligned_img_faults
#assert_std3 s2_04_tail_partial_word_faults
#assert_std3 s2_04_aligned_nop_steps

#assert_std3 s2_05_decode_rejects_ldp_rt_eq_rt2
#assert_std3 s2_05_decode_rejects_ldp_pre_wb_overlap
#assert_std3 s2_05_decode_rejects_stp_pre_wb_overlap
#assert_std3 s2_05_decode_rejects_ldp_post_rt_eq_rt2
#assert_std3 s2_05_decode_rejects_stp_post_wb_overlap
#assert_std3 s2_05_decode_accepts_stp_same_src
#assert_std3 s2_05_decode_accepts_stp_xzr_sp_pre
#assert_std3 s2_05_decode_accepts_valid_ldp_sp_post
#assert_std3 s2_05_encode_rejects_ldp_rt_eq_rt2
#assert_std3 s2_05_encode_rejects_stp_wb_overlap

#assert_std3 s2_08_adrp_rejects_label
#assert_std3 s2_08_adrp_accepts_aligned_int64

#assert_std3 s2_09_decodeBitMask_accepts_immr_ge_e
#assert_std3 s2_09_decodeWord_accepts_noncanonical_and_w0_w1_1
#assert_std3 s2_09_decodeBitMask_still_rejects_all_ones

#assert_std3 s2_10_elfLower_local_block_adrp_defined_not_undef

#assert_std3 s2_11_x64_stepB_rejects_std
#assert_std3 s2_11_x64_stepB_rejects_cld
#assert_std3 s2_11_arm64_stepB_rejects_x18_write
#assert_std3 s2_11_arm64_noLitAddrProg_rejects_x18_write

end LeanQbeTest.T.SoundnessP0IsaByteSemTest
