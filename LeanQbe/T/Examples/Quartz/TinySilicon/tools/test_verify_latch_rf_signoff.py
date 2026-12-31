#!/usr/bin/env python3
"""Unit tests for verify_latch_rf_signoff.py (positive & adversarial negative coverage)."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_latch_rf_signoff as vlr


POS_NETLIST = """
module rf_top (clk, rst_n, main_en, we, wsel, din0, din1, r0_0, r0_1, r1_0, r1_1);
  input clk;
  input rst_n;
  input main_en;
  input we;
  input wsel;
  input din0;
  input din1;
  output r0_0;
  output r0_1;
  output r1_0;
  output r1_1;
  wire n_wsel, we_main, en0, en1, gclk_main, gclk0, gclk1, d0, d1;
  wire wd0, wd1, wd0_b, wd1_n;
  sg13cmos5l_inv_1 u_inv_s (.A(wsel), .Y(n_wsel));
  sg13cmos5l_and2_1 u_we_m (.A(main_en), .B(we), .X(we_main));
  sg13cmos5l_and2_1 u_en0 (.A(we_main), .B(n_wsel), .X(en0));
  sg13cmos5l_and2_1 u_en1 (.A(we_main), .B(wsel), .X(en1));
  sg13cmos5l_lgcp_1 u_icg_main (.CLK(clk), .GATE(main_en), .GCLK(gclk_main));
  sg13cmos5l_lgcp_1 u_icg0 (.CLK(clk), .GATE(en0), .GCLK(gclk0));
  sg13cmos5l_lgcp_1 u_icg1 (.CLK(clk), .GATE(en1), .GCLK(gclk1));
  sg13cmos5l_xor2_1 u_fb0 (.A(r0_0), .B(din0), .X(d0));
  sg13cmos5l_xor2_1 u_fb1 (.A(r0_1), .B(din1), .X(d1));
  sg13cmos5l_dfrbpq_1 u_wd0 (.CLK(gclk_main), .D(d0), .RESET_B(rst_n), .Q(wd0));
  sg13cmos5l_dfrbpq_1 u_wd1 (.CLK(gclk_main), .D(d1), .RESET_B(rst_n), .Q(wd1));
  sg13cmos5l_buf_1 u_b0 (.A(wd0), .X(wd0_b));
  sg13cmos5l_inv_1 u_i1 (.A(wd1), .Y(wd1_n));
  sg13cmos5l_dlhrq_1 u_r0_0 (.GATE(gclk0), .D(wd0_b), .RESET_B(rst_n), .Q(r0_0));
  sg13cmos5l_dlhrq_1 u_r0_1 (.GATE(gclk0), .D(wd1_n), .RESET_B(rst_n), .Q(r0_1));
  sg13cmos5l_dlhrq_1 u_r1_0 (.GATE(gclk1), .D(wd0_b), .RESET_B(rst_n), .Q(r1_0));
  sg13cmos5l_dlhrq_1 u_r1_1 (.GATE(gclk1), .D(wd1_n), .RESET_B(rst_n), .Q(r1_1));
endmodule
"""


class TestVerifyLatchRfSignoff(unittest.TestCase):
    def test_pos_zero_bypass_netlist(self) -> None:
        aud = vlr.audit_latch_netlist(POS_NETLIST, expected_ff=2, expected_dlhrq=4)
        self.assertTrue(aud.passed, aud.errors)
        self.assertEqual(aud.dff_count, 2)
        self.assertEqual(aud.dlhrq_count, 4)
        self.assertEqual(aud.unintended_latch_count, 0)
        self.assertEqual(aud.inverted_data_latches, 2)
        self.assertEqual(len(aud.staging_dffs), 2)
        self.assertEqual(len(aud.latch_icgs), 2)

    def test_neg_comb_loop_rejected(self) -> None:
        bad = """
        module bad (clk, rst_n, en, din, q);
          input clk, rst_n, en, din;
          output q;
          wire gclk, fb;
          sg13cmos5l_lgcp_1 u_icg (.CLK(clk), .GATE(en), .GCLK(gclk));
          sg13cmos5l_xor2_1 u_fb (.A(q), .B(din), .X(fb));
          sg13cmos5l_dlhrq_1 u_lat (.GATE(gclk), .D(fb), .RESET_B(rst_n), .Q(q));
        endmodule
        """
        aud = vlr.audit_latch_netlist(bad)
        self.assertFalse(aud.passed)
        self.assertTrue(any("comb-loop risk" in e for e in aud.errors))

    def test_neg_staging_leak_rejected(self) -> None:
        bad = """
        module bad (clk, rst_n, en, din, q, leak);
          input clk, rst_n, en, din;
          output q, leak;
          wire gclk, wd;
          sg13cmos5l_lgcp_1 u_icg (.CLK(clk), .GATE(en), .GCLK(gclk));
          sg13cmos5l_dfrbpq_1 u_wd (.CLK(clk), .D(din), .RESET_B(rst_n), .Q(wd));
          sg13cmos5l_dlhrq_1 u_lat (.GATE(gclk), .D(wd), .RESET_B(rst_n), .Q(q));
          sg13cmos5l_buf_1 u_leak (.A(wd), .X(leak));
        endmodule
        """
        aud = vlr.audit_latch_netlist(bad)
        self.assertFalse(aud.passed)
        self.assertTrue(any("leaks to module output" in e for e in aud.errors))

    def test_neg_unintended_dlhq_and_banned_nor4_rejected(self) -> None:
        bad = """
        module bad (clk, rst_n, en, din, q, y);
          input clk, rst_n, en, din;
          output q, y;
          sg13cmos5l_dlhq_1 u_lk (.GATE(clk), .D(din), .Q(q));
          sg13cmos5l_nor4_1 u_n4 (.A(en), .B(din), .C(en), .D(din), .Y(y));
        endmodule
        """
        aud = vlr.audit_latch_netlist(bad)
        self.assertFalse(aud.passed)
        self.assertEqual(aud.unintended_latch_count, 1)
        self.assertIn("sg13cmos5l_nor4_1", aud.banned_cells)

    def test_opensta_tcl_and_parser(self) -> None:
        tcl = vlr.emit_opensta_latch_tcl(period_ns=20.0, duty_min_frac=0.40, hold_uncert_ns=0.25)
        self.assertIn("-waveform {0.0 8.0000}", tcl)
        self.assertIn("-min_pulse_width", tcl)
        self.assertIn("-recovery -removal", tcl)

        good_log = """
LATCH_STA_COUNT=480
=== CHECK 1A: STAGING_DFF -> DLHRQ.D SETUP (CLOSING NEGEDGE) ===
   7.4210   slack (MET)
=== CHECK 1B: STAGING_DFF -> DLHRQ.D HOLD (CLOSING NEGEDGE) ===
   9.8120   slack (MET)
=== CHECK 2: DLHRQ.Q -> DOWNSTREAM FF HOLD (POSEDGE LAUNCH) ===
   0.0840   slack (MET)
=== CHECK 3: DLHRQ.GATE MINIMUM PULSE WIDTH ===
   6.9100   slack (MET)
=== CHECK 4: ASYNC RESET RECOVERY & REMOVAL ===
   2.3400   slack (MET)
"""
        res = vlr.parse_opensta_latch_log(good_log)
        self.assertTrue(res["sta_pass"], res)
        self.assertEqual(res["latch_sta_count"], 480)

        bad_log = good_log.replace("0.0840   slack (MET)", "-0.0150   slack (VIOLATED)")
        res_bad = vlr.parse_opensta_latch_log(bad_log)
        self.assertFalse(res_bad["sta_pass"])
        self.assertTrue(any("hold_from_latch" in e for e in res_bad["errors"]))


if __name__ == "__main__":
    unittest.main()
