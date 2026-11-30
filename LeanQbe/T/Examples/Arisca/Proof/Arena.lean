/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Header
public import LeanQbe.T.Examples.Arisca.Spec.Ctx
public import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Arena`

Re-exports `Arisca.Spec.Ctx` (`ArCtxState`, `ArCtxLengthsOk`, `arCtxTree`, `arCtxMem`) and
`Arisca.Proofs.Lib.Ctx` (`arCtxMem_to_region`, `region_to_arCtxMem`, and all `@[c0_load]` /
`@[c0_store]` accessors). Retired in Wave 3 (`A12`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Spec (ArCtxState ArCtxLengthsOk arCtxTree arCtxMem)

namespace ArCtxState
export LeanQbe.T.Examples.Arisca.Spec.ArCtxState (
  w wlen top mlo mhi aig aig_pad olit art nw pos bind in_net out_ref rule_off rule_n partner
  flipped stk_n stk_p memo_n memo_v dense gsy gcl gch g_lmask g_tin g_tto rs_m rs_l rs_h
  rs_pool rs_ptop rs_pcap tm ts tl th pool ptop pcap qm qs ql qh ix ix2 bx vq_off vq vq_skip
  rm rm2 rl rh rl2 rh2 rpool rpcap cur_rm cur_rl cur_rh cur_rp n_out M I A O spec n_in n_nets
  n_gates n_cones n_main rs_n rs_cap tc tn tcap pc qn qcap rcap cur_nr g_outs g_innet g_inneg
  g_lnode g_vs pad_end modW blk0 blk1 blk2 u32Blk)
end ArCtxState

export LeanQbe.T.Examples.Arisca.Proofs.Lib (arCtxMem_to_region region_to_arCtxMem load_w
  load_w_off0 load_wlen load_top load_mlo load_mhi load_aig load_aig_pad load_olit load_art
  load_nw load_pos load_bind load_in_net load_out_ref load_rule_off load_rule_n load_partner
  load_flipped load_stk_n load_stk_p load_memo_n load_memo_v load_dense load_gsy load_gcl
  load_gch store_w store_w_off0 store_wlen store_top store_mlo store_mhi store_aig store_aig_pad
  store_olit store_art store_nw store_pos store_bind store_in_net store_out_ref store_rule_off
  store_rule_n store_partner store_flipped store_stk_n store_stk_p store_memo_n store_memo_v
  store_dense store_gsy store_gcl store_gch load_rs_m load_rs_l load_rs_h load_rs_pool
  load_rs_ptop load_rs_pcap store_rs_m store_rs_l store_rs_h store_rs_pool store_rs_ptop
  store_rs_pcap load_ptop load_pcap load_qm load_qs load_ql load_qh load_ix load_ix2 load_bx
  load_vq_off load_vq load_vq_skip load_rm load_rm2 load_rl load_rh load_rl2 load_rh2 load_rpool
  load_rpcap load_cur_rm load_cur_rl load_cur_rh load_cur_rp store_ptop store_pcap store_qm
  store_qs store_ql store_qh store_ix store_ix2 store_bx store_vq_off store_vq store_vq_skip
  store_rm store_rm2 store_rl store_rh store_rl2 store_rh2 store_rpool store_rpcap store_cur_rm
  store_cur_rl store_cur_rh store_cur_rp load_n_out load_M load_I load_A load_O load_spec
  load_n_in load_n_nets load_n_gates load_n_cones load_n_main load_rs_n load_rs_cap load_tc
  load_tn load_tcap load_pc load_qn load_qcap load_rcap load_cur_nr load_pad_end store_n_out
  store_M store_I store_A store_O store_spec store_n_in store_n_nets store_n_gates store_n_cones
  store_n_main store_rs_n store_rs_cap store_tc store_tn store_tcap store_pc store_qn store_qcap
  store_rcap store_cur_nr store_pad_end load_g_lmask_u32 store_g_lmask_u32 load_g_tin_u32
  store_g_tin_u32 load_g_tto_u32 load_g_tto_off store_g_tto_u32 load_tm_u32 store_tm_off
  load_ts_u32 store_ts_off load_tl_u32 store_tl_off load_th_u32 store_th_off load_pool_u32
  store_pool_off load_g_outs_u32 load_g_outs_off store_g_outs_u32 load_g_innet_u32
  store_g_innet_u32 load_g_inneg_u32 load_g_inneg_off store_g_inneg_u32 load_g_lnode_u32
  store_g_lnode_u32 load_g_vs_u32 store_g_vs_u32 store_g_vs_off)

end LeanQbe.T.Examples.Arisca.Proof

end
