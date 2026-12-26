  always @(negedge ext_sck) if (rst_n && !epd_cs_n_ext) begin
    if (epd_bit_cnt == 0) begin
      epd_tx_sh = epd_tx_byte;
      if (use_dly) epd_miso_raw <= #(slave_tv) epd_tx_byte[7]; else epd_miso_raw <= epd_tx_byte[7];
    end else begin
      epd_tx_sh = {epd_tx_sh[6:0], 1'b1};
      if (use_dly) epd_miso_raw <= #(slave_tv) epd_tx_sh[7]; else epd_miso_raw <= epd_tx_sh[7];
    end
  end

  // ===========================================================================
  // 5B. Spec-Compliant microSD SPI Model (`>= 74` Slow CS-High Clocks + `CMD55/ACMD41`
  //     + `NCR=2` + Fragmented Multi-Cluster `FAT32` Disk `3->5->8->11->12->15->18->19->21`)
  // ===========================================================================
  localparam integer SD_ST_IDLE = 0, SD_ST_RESP = 1, SD_ST_RESP_TO_DATA = 2, SD_ST_DATA_BLK = 3;

  reg [7:0]  sd_cmd_buf  [0:5];
  reg [7:0]  sd_q        [0:15];
  integer    sd_state = SD_ST_IDLE, sd_cmd_pos = 0, sd_q_len = 0, sd_q_idx = 0;
  integer    sd_bit_cnt = 0, sd_sec_pos = 0;
  reg [31:0] sd_cur_lba = 32'd0;
  reg        sd_multi_mode = 1'b0;
  reg [7:0]  sd_rx_sh = 8'h00, sd_tx_byte = 8'hFF, sd_tx_sh = 8'hFF;

  integer    sd_cs_high_dummy_clks = 0;
  integer    sd_slow_clk_edges     = 0;
  real       sd_last_pre_sck_ns    = 0.0;
  reg        sd_preamble74_ok = 1'b0, sd_in_idle = 1'b0, sd_ready = 1'b0, sd_app_cmd_next = 1'b0;
  integer    sd_acmd41_polls = 0;
  reg        sd_cmd0_ok = 1'b0, sd_cmd8_ok = 1'b0, sd_cmd55_ok = 1'b0, sd_acmd41_ok = 1'b0;
  reg        sd_cmd58_ok = 1'b0, sd_cmd17_ok = 1'b0, sd_cmd18_ok = 1'b0, sd_cmd12_ok = 1'b0;
  integer    sd_pwr_or_mux_errs = 0;
  integer    sd_premature_cs_deassert_errs = 0;
  reg [15:0] sd_cur_sec_crc16 = 16'h0000;

  function [7:0] sd_disk_byte;
    input [31:0] lba;
    input integer off;
    integer clus, sec_in_clus, log_c, file_sec, file_byte, fat_idx, lane;
    reg [31:0] fat_val;
    begin
      if (!prod_mode) begin
        sd_disk_byte = (lba == 32'd0 && off < SD_READ_BYTES) ? exp_sd_sec0[off] : 8'h00;
      end else if (lba == 32'd0) begin
        case (off)
          11: sd_disk_byte = 8'h00;
          12: sd_disk_byte = 8'h02;
          13: sd_disk_byte = 8'd32;
          14: sd_disk_byte = 8'd32;
          15: sd_disk_byte = 8'h00;
          16: sd_disk_byte = 8'd2;
          36: sd_disk_byte = 8'd16;
          44: sd_disk_byte = 8'd2;
          510: sd_disk_byte = 8'h55;
          511: sd_disk_byte = 8'hAA;
          default: sd_disk_byte = 8'h00;
        endcase
      end else if (lba == 32'd32 || lba == 32'd48) begin
        fat_idx = off >> 2;
        lane    = off & 3;
        case (fat_idx)
          0:  fat_val = 32'h0FFF_FFF8;
          1:  fat_val = 32'h0FFF_FFFF;
          2:  fat_val = 32'h0FFF_FFFF;
          3:  fat_val = 32'd5;
          5:  fat_val = 32'd8;
          8:  fat_val = 32'd11;
          11: fat_val = 32'd12;
          12: fat_val = 32'd15;
          15: fat_val = 32'd18;
          18: fat_val = 32'd19;
          19: fat_val = 32'd21;
          21: fat_val = 32'h0FFF_FFFF;
          default: fat_val = 32'd0;
        endcase
        sd_disk_byte = (fat_val >> (lane * 8)) & 8'hFF;
      end else if (lba == 32'd64) begin
        case (off)
          0:  sd_disk_byte = "B";
          1:  sd_disk_byte = "O";
          2:  sd_disk_byte = "O";
          3:  sd_disk_byte = "K";
          4:  sd_disk_byte = "0";
          5:  sd_disk_byte = "1";
          6:  sd_disk_byte = " ";
          7:  sd_disk_byte = " ";
          8:  sd_disk_byte = "X";
          9:  sd_disk_byte = "4";
          10: sd_disk_byte = "P";
          11: sd_disk_byte = 8'h20;
          20: sd_disk_byte = 8'h00;
          21: sd_disk_byte = 8'h00;
          26: sd_disk_byte = 8'd3;
          27: sd_disk_byte = 8'h00;
          28: sd_disk_byte = 8'h00;
          29: sd_disk_byte = 8'h40;
          30: sd_disk_byte = 8'h02;
          31: sd_disk_byte = 8'h00;
          default: sd_disk_byte = 8'h00;
        endcase
      end else if (lba >= 32'd96) begin
        clus        = 2 + ((lba - 32'd64) >> 5);
        sec_in_clus = (lba - 32'd64) & 31;
        case (clus)
          3:  log_c = 0;
          5:  log_c = 1;
          8:  log_c = 2;
          11: log_c = 3;
          12: log_c = 4;
          15: log_c = 5;
          18: log_c = 6;
          19: log_c = 7;
          21: log_c = 8;
          default: log_c = -1;
        endcase
        if (log_c < 0) begin
          sd_disk_byte = 8'hDE;
        end else begin
          file_sec     = log_c * 32 + sec_in_clus;
          file_byte    = file_sec * 512 + off;
          sd_disk_byte = ((file_byte * 37 + 13) ^ (file_sec * 7) ^ 8'h5A) & 8'hFF;
        end
      end else begin
        sd_disk_byte = 8'h00;
      end
    end
  endfunction

  always @(negedge sd_pwr_on or negedge rst_n) begin
    sd_state              = SD_ST_IDLE;
    sd_cmd_pos            = 0;
    sd_bit_cnt            = 0;
    sd_multi_mode         = 1'b0;
    sd_in_idle            = 1'b0;
    sd_ready              = 1'b0;
    sd_app_cmd_next       = 1'b0;
    sd_acmd41_polls       = 0;
    sd_cs_high_dummy_clks = 0;
    sd_last_pre_sck_ns    = 0.0;
    sd_tx_byte            = 8'hFF;
    sd_miso_oe            = 1'b0;
    sd_miso_raw           <= 1'b1;
  end

  always @(negedge sd_cs_n_ext) if (rst_n) begin
    sd_bit_cnt = 0;
    sd_rx_sh   = 8'h00;
    sd_miso_oe = 1'b1;
    if (use_dly) sd_miso_raw <= #(slave_tv) sd_tx_byte[7]; else sd_miso_raw <= sd_tx_byte[7];
    if (!sd_pwr_on || !sd_mux_tt) sd_pwr_or_mux_errs = sd_pwr_or_mux_errs + 1;
  end
  always @(posedge sd_cs_n_ext) begin
    sd_miso_oe  = 1'b0;
    sd_miso_raw <= 1'b1;
    if (rst_n && sd_pwr_on) begin
      if (sd_state != SD_ST_IDLE || sd_multi_mode || sd_cmd_pos != 0) begin
        sd_premature_cs_deassert_errs = sd_premature_cs_deassert_errs + 1;
      end
      sd_state      = SD_ST_IDLE;
      sd_multi_mode = 1'b0;
      sd_cmd_pos    = 0;
      sd_q_len      = 0;
      sd_q_idx      = 0;
      sd_sec_pos    = 0;
      sd_bit_cnt    = 0;
      sd_tx_byte    = 8'hFF;
    end
  end

  always @(posedge ext_sck) if (rst_n && sd_pwr_on && sd_mux_tt &&
                                (sd_cs_n_ext === 1'b1) && (epd_cs_n_ext === 1'b1) &&
                                (ext_fl_cs_n === 1'b1) && (ext_ps_cs_n === 1'b1) &&
                                (epd_mosi_ext === 1'b1)) begin
    if (sd_last_pre_sck_ns > 0.0 && ($realtime - sd_last_pre_sck_ns) >= 2400.0) begin
      sd_slow_clk_edges = sd_slow_clk_edges + 1;
    end
    sd_last_pre_sck_ns    = $realtime;
    sd_cs_high_dummy_clks = sd_cs_high_dummy_clks + 1;
    if (sd_cs_high_dummy_clks >= 74 && sd_slow_clk_edges >= 70) begin
      sd_preamble74_ok = 1'b1;
    end
  end

  always @(posedge ext_sck) if (rst_n && sd_pwr_on && !sd_cs_n_ext) begin : sd_spi_rx
    reg [7:0]  b;
    reg [5:0]  cidx;
    reg [31:0] carg;
    b = {sd_rx_sh[6:0], epd_mosi_ext};
    sd_rx_sh = b;
    sd_bit_cnt = sd_bit_cnt + 1;
    if (sd_bit_cnt == 8) begin
      sd_bit_cnt = 0;

      if (sd_state == SD_ST_DATA_BLK && sd_multi_mode && sd_cmd_pos == 0 && b == 8'h4C) begin
        sd_state      = SD_ST_IDLE;
        sd_multi_mode = 1'b0;
        sd_cmd_buf[0] = b;
        sd_cmd_pos    = 1;
        sd_tx_byte    = 8'hFF;
      end else if (sd_state == SD_ST_IDLE) begin
        sd_tx_byte = 8'hFF;
        if (sd_cmd_pos == 0) begin
          if ((b & 8'hC0) == 8'h40) begin
            sd_cmd_buf[0] = b;
            sd_cmd_pos    = 1;
          end
        end else begin
          sd_cmd_buf[sd_cmd_pos] = b;
          sd_cmd_pos = sd_cmd_pos + 1;
          if (sd_cmd_pos == 6) begin
            sd_cmd_pos = 0;
            cidx = sd_cmd_buf[0][5:0];
            carg = {sd_cmd_buf[1], sd_cmd_buf[2], sd_cmd_buf[3], sd_cmd_buf[4]};
            sd_q_idx = 0;
            sd_q_len = 0;

            if (cidx == 6'd0) begin
              if (sd_preamble74_ok) begin
                sd_in_idle      = 1'b1;
                sd_ready        = 1'b0;
                sd_app_cmd_next = 1'b0;
                sd_acmd41_polls = 0;
                sd_cmd0_ok      = 1'b1;
                sd_q[0] = 8'hFF; sd_q[1] = 8'hFF; sd_q[2] = 8'h01;
                sd_q_len = 3; sd_state = SD_ST_RESP;
              end
            end else if (cidx == 6'd8 && sd_in_idle) begin
              sd_app_cmd_next = 1'b0;
              sd_cmd8_ok      = 1'b1;
              sd_q[0] = 8'hFF; sd_q[1] = 8'hFF; sd_q[2] = 8'h01;
              sd_q[3] = 8'h00; sd_q[4] = 8'h00; sd_q[5] = carg[15:8]; sd_q[6] = carg[7:0];
              sd_q_len = 7; sd_state = SD_ST_RESP;
            end else if (cidx == 6'd55 && sd_in_idle) begin
              sd_app_cmd_next = 1'b1;
              sd_cmd55_ok     = 1'b1;
              sd_q[0] = 8'hFF; sd_q[1] = 8'hFF; sd_q[2] = sd_ready ? 8'h00 : 8'h01;
              sd_q_len = 3; sd_state = SD_ST_RESP;
            end else if (cidx == 6'd41 && sd_in_idle) begin
              if (!sd_app_cmd_next) begin
                sd_q[0] = 8'hFF; sd_q[1] = 8'hFF; sd_q[2] = 8'h05;
                sd_q_len = 3; sd_state = SD_ST_RESP;
              end else begin
                sd_app_cmd_next = 1'b0;
                sd_acmd41_polls = sd_acmd41_polls + 1;
                if (sd_acmd41_polls >= 2 && (carg & 32'h4000_0000) != 32'd0) begin
                  sd_ready     = 1'b1;
                  sd_acmd41_ok = 1'b1;
                  sd_q[0] = 8'hFF; sd_q[1] = 8'hFF; sd_q[2] = 8'h00;
                end else begin
                  sd_q[0] = 8'hFF; sd_q[1] = 8'hFF; sd_q[2] = 8'h01;
                end
                sd_q_len = 3; sd_state = SD_ST_RESP;
              end
            end else if (cidx == 6'd58 && sd_in_idle) begin
              sd_app_cmd_next = 1'b0;
              if (sd_ready) sd_cmd58_ok = 1'b1;
              sd_q[0] = 8'hFF; sd_q[1] = 8'hFF; sd_q[2] = sd_ready ? 8'h00 : 8'h01;
              sd_q[3] = sd_ready ? 8'hC0 : 8'h40;
              sd_q[4] = 8'hFF; sd_q[5] = 8'h80; sd_q[6] = 8'h00;
              sd_q_len = 7; sd_state = SD_ST_RESP;
            end else if (cidx == 6'd12) begin
              sd_app_cmd_next = 1'b0;
              sd_multi_mode   = 1'b0;
              sd_cmd12_ok     = 1'b1;
              sd_q[0] = 8'hFF; sd_q[1] = 8'hFF; sd_q[2] = 8'h00; sd_q[3] = 8'h00; sd_q[4] = 8'hFF;
              sd_q_len = 5; sd_state = SD_ST_RESP;
            end else if ((cidx == 6'd17 || cidx == 6'd18) && sd_ready) begin
              sd_app_cmd_next = 1'b0;
              sd_cur_lba      = carg;
              sd_multi_mode   = (cidx == 6'd18);
              if (cidx == 6'd17) sd_cmd17_ok = 1'b1;
              else               sd_cmd18_ok = 1'b1;
              sd_q[0] = 8'hFF; sd_q[1] = 8'hFF; sd_q[2] = 8'h00;
              sd_q_len = 3; sd_state = SD_ST_RESP_TO_DATA;
            end
            if (sd_q_len > 0) sd_tx_byte = sd_q[0];
          end
        end
      end else if (sd_state == SD_ST_RESP || sd_state == SD_ST_RESP_TO_DATA) begin
        sd_q_idx = sd_q_idx + 1;
        if (sd_q_idx < sd_q_len) begin
          sd_tx_byte = sd_q[sd_q_idx];
        end else if (sd_state == SD_ST_RESP_TO_DATA) begin
          sd_state   = SD_ST_DATA_BLK;
          sd_sec_pos = 0;
          sd_tx_byte = 8'hFE;
        end else begin
          sd_state   = SD_ST_IDLE;
          sd_tx_byte = 8'hFF;
        end
      end else if (sd_state == SD_ST_DATA_BLK) begin
        if (sd_sec_pos == 0) begin
          sd_sec_pos       = 1;
          sd_tx_byte       = sd_disk_byte(sd_cur_lba, 0);
          sd_cur_sec_crc16 = crc16_sd_ccitt_byte(16'h0000, sd_tx_byte);
        end else if (sd_sec_pos < 512) begin
          sd_tx_byte       = sd_disk_byte(sd_cur_lba, sd_sec_pos);
          sd_cur_sec_crc16 = crc16_sd_ccitt_byte(sd_cur_sec_crc16, sd_tx_byte);
          sd_sec_pos       = sd_sec_pos + 1;
        end else if (sd_sec_pos == 512) begin
          sd_tx_byte = sd_cur_sec_crc16[15:8];
          sd_sec_pos = 513;
        end else if (sd_sec_pos == 513) begin
          sd_tx_byte = sd_cur_sec_crc16[7:0];
          sd_sec_pos = 514;
        end else if (sd_sec_pos == 514) begin
          if (sd_multi_mode) begin
            sd_cur_lba = sd_cur_lba + 32'd1;
            sd_sec_pos = 515;
            sd_tx_byte = 8'hFF;
          end else begin
            sd_state   = SD_ST_IDLE;
            sd_tx_byte = 8'hFF;
          end
        end else begin
          sd_sec_pos = 0;
          sd_tx_byte = 8'hFE;
        end
      end
    end
  end

  always @(negedge ext_sck) if (rst_n && !sd_cs_n_ext) begin
    if (sd_bit_cnt == 0) begin
      sd_tx_sh = sd_tx_byte;
      if (use_dly) sd_miso_raw <= #(slave_tv) sd_tx_byte[7]; else sd_miso_raw <= sd_tx_byte[7];
    end else begin
      sd_tx_sh = {sd_tx_sh[6:0], 1'b1};
      if (use_dly) sd_miso_raw <= #(slave_tv) sd_tx_sh[7]; else sd_miso_raw <= sd_tx_sh[7];
    end
  end

  // ===========================================================================
  // 6. ESP32-C5 UART0 BFM @ 1.000 Mbps (Hardware CTS# Gated on uo_out[6]!)
  //    + Safety / Contention / SN74LVC1G74 Clock-Gate / PCAL6416A Wake Monitors
  // ===========================================================================
  reg [7:0] c5_tx_buf [0:279];
  integer   c5_tx_len = 0, c5_tx_idx = 0, c5_tx_wait = 0, c5_tx_bit = 0, c5_tx_div = 0;
  reg       c5_tx_active = 1'b0, c5_tx_in_byte = 1'b0;
  reg [9:0] c5_tx_frame = 10'h3FF;
  reg       c5_in_cts_stall = 1'b0;
  integer   c5_cts_stall_events = 0;
  integer   c5_cts_stall_cycles = 0;

  integer   u_phase = 0, u_idx = 0;
  reg [7:0] ack_buf [0:4];
  reg [7:0] telem_b [0:12];
  reg       got_boot_aa = 1'b0, c5_ping_ack_ok = 1'b0, c5_chunk_ack_ok = 1'b0, c5_burst256_ack_ok = 1'b0;
  reg       got_telem = 1'b0, got_slp = 1'b0, got_wdt = 1'b0, got_wdt_ok = 1'b0;
  reg       got_reve_pass = 1'b0, got_final_aa = 1'b0, got_fail = 1'b0;
  reg       cold_boot_fout_zero_ok = 1'b0;
  reg       sw_rst_wifi_was_off_ok = 1'b0;
  reg       sw_rst_r_wifi_def_pu_on_ok = 1'b0;
  reg       sw_rst_recovery_ok     = 1'b0;
  integer   sw_rst_cnt             = 0;
  reg [7:0] fail_b = 8'h00;

  integer   p_phase = 0;
  integer   p_wait_cnt = 0;
  integer   p_in1_snap = 0;
  reg       prod_begin_ack_ok = 1'b0, prod_oob_nak_ok = 1'b0, prod_commit_ack_ok = 1'b0;
  reg       prod_underflow_begin_ok = 1'b0, prod_underflow_nak_ok = 1'b0;
  reg       prod_arena_cap_nak_ok = 1'b0, prod_arena_cap_ack_ok = 1'b0, prod_ceil_straddle_nak_ok = 1'b0;
  reg       prod_fl_ack_ok = 1'b0, prod_wireless_turn_ok = 1'b0, prod_fat32_turn_ok = 1'b0;
  reg       prod_status_ok = 1'b0, prod_prepare_off_ack_ok = 1'b0, prod_done = 1'b0;
  reg [7:0] prod_stat_soc = 8'h00, prod_stat_fl = 8'h00, prod_stat_streak = 8'h00;

  reg [15:0] fw_c5_crc16 = 16'h0000, fw_sd_crc16 = 16'h0000, fw_vbat_mv = 16'h0000;
  reg [7:0]  fw_dtcm_b   = 8'hFF;

  reg       sleep_ok = 1'b0, sleep_wifi_off = 1'b0;
  reg       sleep_periph_off = 1'b0, sleep_ioexp_p0_zero = 1'b0, sleep_touch_rst_zero = 1'b0;
  reg       sleep_axc_zero_ok = 1'b0, sleep_fout_off_ok = 1'b0;
  reg       sleep_pd_p13_ok = 1'b0, wake_pu_p13_ok = 1'b0;
  integer   p13_float_err = 0;
  reg       c5_sent_prepare_off = 1'b0, pre_sleep_wifi_was_on = 1'b0;
  wire      silent_c5_sleep_ok = (!c5_sent_prepare_off) && pre_sleep_wifi_was_on &&
                                 sleep_wifi_off && sleep_axc_zero_ok && sleep_fout_off_ok &&
                                 sleep_pd_p13_ok && wake_pu_p13_ok && (p13_float_err == 0);
  integer   slp_axc_zero_cyc  = 0, slp_axc_leak_errs = 0;
  reg       u_epd_buf_ioff_wake_ok = 1'b0;
  reg       slp_woke_waiting_rearm = 1'b0;
  reg       post_wake_strobe_rearm_ok = 1'b0;
  integer   slp_quiet = 0, slp_pin_chg = 0, slp_wake_pulse = 0;
  reg [7:0] prev_uo = 8'h00, prev_uio = 8'h00, prev_oe = 8'h00;

  reg       in_wdt_win = 1'b0, wdt_reboot_ok = 1'b0;
  integer   wdt_fl03_before = 0;
  integer   r7_mutex_errs = 0, demux_contention_errs = 0, sd1_bus_contention_errs = 0, xz_pad_errs = 0;
  integer   touch_rst_backfeed_errs = 0;
  integer   wdt_fl_errs = 0, wdt_cs2_errs = 0;
  integer   fl_hi_cnt = 0, fl_lo_cnt = 0;

  function has_xz8;
    input [7:0] v;
    integer k;
    reg bad;
    begin
      bad = 1'b0;
      for (k = 0; k < 8; k = k + 1) if (v[k] !== 1'b0 && v[k] !== 1'b1) bad = 1'b1;
      has_xz8 = bad;
    end
  endfunction

  always @(negedge clk_48m) if (rst_n && cyc > 24) begin : xz_mon
    integer k;
    if (has_xz8(uo_out) || has_xz8(uio_oe)) xz_pad_errs = xz_pad_errs + 1;
    for (k = 0; k < 8; k = k + 1)
      if (uio_oe[k] === 1'b1 && uio_out[k] !== 1'b0 && uio_out[k] !== 1'b1)
        xz_pad_errs = xz_pad_errs + 1;
  end

  task finalize_and_arm_c5_frame;
    input [7:0]   cmd;
    input [7:0]   seq;
    input integer plen;
    integer k;
    reg [15:0] crc;
    begin
      c5_tx_buf[0] = 8'h54;
      c5_tx_buf[1] = 8'h54;
      c5_tx_buf[2] = cmd;
      c5_tx_buf[3] = seq;
      c5_tx_buf[4] = plen[7:0];
      c5_tx_buf[5] = plen[15:8];
      crc = 16'hFFFF;
      for (k = 0; k < 6 + plen; k = k + 1) crc = crc16_hdlc_byte(crc, c5_tx_buf[k]);
      crc = ~crc;
      c5_tx_buf[6 + plen]     = crc[7:0];
      c5_tx_buf[6 + plen + 1] = crc[15:8];
      c5_tx_len    = 8 + plen;
      c5_tx_idx    = 0;
      c5_tx_wait   = 2400;
      c5_tx_active = 1'b1;
    end
  endtask

  task queue_c5_frame;
    input [7:0]   cmd;
    input [7:0]   seq;
    input integer plen;
    integer k;
    begin
      if (cmd == 8'h11 && plen == (6 + C5_TILE_BYTES)) begin
        c5_tx_buf[6]  = 8'h00; c5_tx_buf[7]  = 8'h00;
        c5_tx_buf[8]  = 8'h00; c5_tx_buf[9]  = 8'h00;
        c5_tx_buf[10] = 8'h00; c5_tx_buf[11] = 8'h00;
        for (k = 0; k < C5_TILE_BYTES; k = k + 1) c5_tx_buf[12 + k] = exp_c5_tile[k];
      end else if (cmd == 8'h11 && plen == (6 + C5_BURST256_LEN)) begin
        c5_tx_buf[6]  = 8'h01; c5_tx_buf[7]  = 8'h00;
        c5_tx_buf[8]  = 8'h00; c5_tx_buf[9]  = prod_mode ? 8'h00 : 8'h04;
        c5_tx_buf[10] = 8'h00; c5_tx_buf[11] = 8'h00;
        for (k = 0; k < C5_BURST256_LEN; k = k + 1) c5_tx_buf[12 + k] = exp_burst256[k];
      end
      finalize_and_arm_c5_frame(cmd, seq, plen);
    end
  endtask

  // Asynchronous +3.7 ns mid-high-phase transient SW_PWR (PCAL6416A P1_2) wake generator during deep sleep!
  always @(posedge clk_48m) begin
    if (!sys_rst_n) begin
      slp_btn_pwr_wake_n <= 1'b1;
      slp_wake_pulse     <= 0;
    end else if (got_slp && !sleep_ok && (tt_y_oe === 1'b0) && (slp_quiet >= 240) && (slp_wake_pulse == 0)) begin
      // Y_TT 48 MHz has been completely stopped for >= 240 cycles! Emit asynchronous +3.7 ns mid-high-phase
      // 12-cycle (250 ns) active-LOW pulse on SW_PWR (P1_2) -> PCAL6416A latches INT#=0 -> clears 1G74 CLR#
      // -> SG-210STF runs 256-cycle startup holdoff -> restarts clean 48.000 MHz clock!
      slp_btn_pwr_wake_n <= #(YTT_WAKE_ASYNC_NS) 1'b0;
      slp_wake_pulse     <= 12;
    end else if (slp_wake_pulse > 0) begin
      slp_wake_pulse <= slp_wake_pulse - 1;
      if (slp_wake_pulse == 1) slp_btn_pwr_wake_n <= 1'b1; // Returns HIGH long before 256-cyc XO startup + I2C read!
    end
  end

  always @(posedge clk_48m) begin : main_mon
    integer cs_low_cnt;
    integer sd1_drv_cnt;
    integer k;
    cyc <= cyc + 1;

    if (!prod_mode && (cyc > 0) && ((cyc % 50000) == 0)) begin
      $display("[REVK HB cyc=%0d] u_phase=%0d i2c=%0d tt_y_oe=%b c5_tx=%b/%0d/%0d cts_stalls=%0d",
               cyc, u_phase, i2c_starts, tt_y_oe, c5_tx_active, c5_tx_idx, c5_tx_len, c5_cts_stall_events);
      $fflush();
    end else if (prod_mode && (cyc > 0) && ((cyc % 250000) == 0)) begin
      $display("[REVK PROD HB cyc=%0d] p_phase=%0d i2c=%0d tt_y_oe=%b epd_ref=%0d sd_18=%b periph=%b",
               cyc, p_phase, i2c_starts, tt_y_oe, epd_prod_refreshes, sd_cmd18_ok, periph_pwr_on);
      $fflush();
    end

    // =========================================================================
    // A. Run A/B/C Self-Test Firmware Monitor (`!prod_mode`)
    // =========================================================================
    if (!prod_mode && rx_v) begin
      if (!(u_phase == 3 && u_idx >= 2) && (rx_b & 8'hF0) == 8'hF0) begin
        got_fail <= 1'b1; fail_b <= rx_b;
        $display("[REVK FW FAIL] crt0 err=0x%02h (code %0d) @ cyc=%0d u_phase=%0d",
                 rx_b, rx_b & 8'h0F, cyc, u_phase);
      end else begin
        case (u_phase)
          0: begin
            if (rx_b == 8'hAA) begin
              got_boot_aa            <= 1'b1;
              cold_boot_fout_zero_ok <= (rx8130_fout_tog == 0) && (rx8130_fout_pin === 1'b0) &&
                                        (tt_mux_sel_counter == TT_DEFAULT_TILE_ID);
              rx8130_osc_started     <= 1'b1; // Start RX8130CE 32.768 kHz XO AFTER cold-boot 0xAA succeeded!
              queue_c5_frame(8'h01, 8'h00, 0);
              u_phase <= 1; u_idx <= 0;
            end
          end
          1: begin
            ack_buf[u_idx] <= rx_b;
            if (u_idx == 4) begin
              if (ack_buf[0] == 8'h54 && ack_buf[1] == 8'h54 &&
                  ack_buf[2] == 8'h80 && ack_buf[3] == 8'h01 && rx_b == 8'h00)
                c5_ping_ack_ok <= 1'b1;
              queue_c5_frame(8'h11, 8'h01, 6 + C5_TILE_BYTES);
              u_phase <= 2; u_idx <= 0;
            end else u_idx <= u_idx + 1;
          end
          2: begin
            ack_buf[u_idx] <= rx_b;
            if (u_idx == 4) begin
              if (ack_buf[0] == 8'h54 && ack_buf[1] == 8'h54 &&
                  ack_buf[2] == 8'h80 && ack_buf[3] == 8'h11 && rx_b == 8'h01)
                c5_chunk_ack_ok <= 1'b1;
              queue_c5_frame(8'h11, 8'h02, 6 + C5_BURST256_LEN);
              u_phase <= 256; u_idx <= 0;
            end else u_idx <= u_idx + 1;
          end
          256: begin
            ack_buf[u_idx] <= rx_b;
            if (u_idx == 4) begin
              if (ack_buf[0] == 8'h54 && ack_buf[1] == 8'h54 &&
                  ack_buf[2] == 8'h80 && ack_buf[3] == 8'h11 && rx_b == 8'h02)
                c5_burst256_ack_ok <= 1'b1;
              u_phase <= 3; u_idx <= 0;
            end else u_idx <= u_idx + 1;
          end
          3: begin
            if (u_idx == 0) begin
              if (rx_b == 8'h52) begin telem_b[0] <= rx_b; u_idx <= 1; end
            end else if (u_idx == 1) begin
              if (rx_b == 8'h45) begin telem_b[1] <= rx_b; u_idx <= 2; end
              else u_idx <= (rx_b == 8'h52) ? 1 : 0;
            end else begin
              telem_b[u_idx] <= rx_b;
              if (u_idx == 8) begin
                got_telem   <= 1'b1;
                if (vdd_3v3_wifi_on && !c5_sent_prepare_off)
                  pre_sleep_wifi_was_on <= 1'b1;
                fw_c5_crc16 <= {telem_b[2], telem_b[3]};
                fw_sd_crc16 <= {telem_b[4], telem_b[5]};
                fw_vbat_mv  <= {telem_b[6], telem_b[7]};
                fw_dtcm_b   <= rx_b;
                u_phase <= 4; u_idx <= 0;
              end else u_idx <= u_idx + 1;
            end
          end
          4: begin
            if      (u_idx == 0 && rx_b == "S") u_idx <= 1;
            else if (u_idx == 1 && rx_b == "L") u_idx <= 2;
            else if (u_idx == 2 && rx_b == "P") u_idx <= 3;
            else if (u_idx == 3 && rx_b == 8'h0A) begin
              got_slp              <= 1'b1;
              sleep_wifi_off       <= wifi_pwr_off;
              sleep_periph_off     <= !periph_pwr_on;
              sleep_ioexp_p0_zero  <= (pcal_out0[0] === 1'b0);
              sleep_touch_rst_zero <= (!touch_pwr_on) && (pcal_out0[5] === 1'b0);
              u_phase <= 5; u_idx <= 0;
            end else u_idx <= (rx_b == "S") ? 1 : 0;
          end
          5: begin
            if      (u_idx == 0 && rx_b == "W") u_idx <= 1;
            else if (u_idx == 1 && rx_b == "D") u_idx <= 2;
            else if (u_idx == 2 && rx_b == "T") u_idx <= 3;
            else if (u_idx == 3 && rx_b == 8'h0A) begin
              got_wdt <= 1'b1; in_wdt_win <= 1'b1; stage_wdt_active <= 1'b1;
              wdt_fl03_before <= u_flash.txns_03;
              u_phase <= 6; u_idx <= 0;
            end else u_idx <= (rx_b == "W") ? 1 : 0;
          end
          6: begin
            if      (u_idx == 0 && rx_b == "W") u_idx <= 1;
            else if (u_idx == 1 && rx_b == "D") u_idx <= 2;
            else if (u_idx == 2 && rx_b == "T") u_idx <= 3;
            else if (u_idx == 3 && rx_b == "_") u_idx <= 4;
            else if (u_idx == 4 && rx_b == "O") u_idx <= 5;
            else if (u_idx == 5 && rx_b == "K") u_idx <= 6;
            else if (u_idx == 6 && rx_b == 8'h0A) begin
              in_wdt_win <= 1'b0; got_wdt_ok <= 1'b1;
              wdt_reboot_ok <= (u_flash.txns_03 > wdt_fl03_before);
              u_phase <= 7; u_idx <= 0;
            end else u_idx <= (rx_b == "W") ? 1 : 0;
          end
          7: begin
            if      (u_idx == 0 && rx_b == "R") u_idx <= 1;
            else if (u_idx == 1 && rx_b == "E") u_idx <= 2;
            else if (u_idx == 2 && rx_b == "V") u_idx <= 3;
            else if (u_idx == 3 && rx_b == "E") u_idx <= 4;
            else if (u_idx == 4 && rx_b == "_") u_idx <= 5;
            else if (u_idx == 5 && rx_b == "P") u_idx <= 6;
            else if (u_idx == 6 && rx_b == "A") u_idx <= 7;
            else if (u_idx == 7 && rx_b == "S") u_idx <= 8;
            else if (u_idx == 8 && rx_b == "S") u_idx <= 9;
            else if (u_idx == 9 && rx_b == 8'h0A) begin
              got_reve_pass <= 1'b1; u_phase <= 8; u_idx <= 0;
            end else u_idx <= (rx_b == "R") ? 1 : 0;
          end
          8: begin
            if (rx_b == 8'hAA) begin
              got_final_aa           <= 1'b1;
              in_wdt_win             <= 1'b0;
              stage_wdt_active       <= 1'b0;
              // Verify worst-case R1R8-H1/R2K8-H2 precondition: VDD_3V3_WIFI == 0 V (C5 OFF!) & FOUT == 0!
              sw_rst_wifi_was_off_ok <= wifi_pwr_off && (!rx8130_fout_en);
              rx8130_osc_started     <= 1'b0; // Hold FOUT static 0 throughout SW_RST re-bootstrap too!
              sw_rst_cnt             <= 0;
              u_phase                <= 9;
            end
          end
          9: begin
            if (rx_b == 8'hAA && sw_rst_cnt >= 20 && ena && rst_n && vdd_3v3_wifi_on) begin
              sw_rst_recovery_ok <= sw_rst_wifi_was_off_ok && sw_rst_r_wifi_def_pu_on_ok &&
                                    (c5_s4_boot_runs >= 2) && (tt_mux_sel_counter == TT_DEFAULT_TILE_ID);
              u_phase            <= 10;
            end
          end
        endcase
      end
    end

    // R1R8-H1 / R2K8-H2 SW_RST Pinhole Pulse Sequencer in Runs A/B/C (u_phase == 9):
    //   Presses SW_RST (SYS_RST_N = 0) while VDD_3V3_WIFI == 0 V -> PCAL6416A resets to Hi-Z ->
    //   R_WIFI_DEF_PU (100 kOhm) pulls WIFI_SW_ON = 1 -> VDD_3V3_WIFI turns ON -> C5 re-runs S4-VULN-1
    //   U_TTLATCH -> TTIHP27a reboots from QSPI Flash & emits fresh 0xAA!
    if (!prod_mode && u_phase == 9) begin
      if (sw_rst_cnt < 4) begin
        sw_rst_cnt <= sw_rst_cnt + 1;
      end else if (sw_rst_cnt < 20) begin
        sw_rst_pinhole_n <= 1'b0;
        if (vdd_3v3_wifi_on && !ena && !rst_n && (pcal_cfg0 === 8'hFF)) begin
          sw_rst_r_wifi_def_pu_on_ok <= 1'b1;
        end
        sw_rst_cnt <= sw_rst_cnt + 1;
      end else begin
        sw_rst_pinhole_n <= 1'b1;
        if (sw_rst_cnt < 100) sw_rst_cnt <= sw_rst_cnt + 1;
      end
    end

    // =========================================================================
    // B. Run D (`+PROD_MODE=1`) Shipped Production Firmware (`ttink_x4p_reve_prod_fw.hex`)
    // =========================================================================
    if (prod_mode) begin
      if (rx_v) begin
        if (p_phase == 0) begin
          if (rx_b == 8'hAA) begin
            got_boot_aa            <= 1'b1;
            cold_boot_fout_zero_ok <= (rx8130_fout_tog == 0) && (rx8130_fout_pin === 1'b0) &&
                                      (tt_mux_sel_counter == TT_DEFAULT_TILE_ID);
            rx8130_osc_started     <= 1'b1; // Start RX8130CE 32.768 kHz XO AFTER cold-boot 0xAA succeeded!
            p_phase                <= 1;
            p_wait_cnt             <= 0;
          end
        end else if ((p_phase >= 3 && p_phase <= 7) || (p_phase >= 30 && p_phase <= 34) || (p_phase == 72)) begin
          ack_buf[u_idx] <= rx_b;
          if (u_idx == 4) begin
            u_idx <= 0;
            case (p_phase)
              30: begin
                if (ack_buf[0] == 8'h54 && ack_buf[1] == 8'h54 &&
                    ack_buf[2] == 8'h80 && ack_buf[3] == 8'h10 && rx_b == 8'h10)
                  prod_underflow_begin_ok <= 1'b1;
                c5_tx_buf[6]  = 8'h00; c5_tx_buf[7]  = 8'h00;
                c5_tx_buf[8]  = 8'h00; c5_tx_buf[9]  = 8'h00;
                c5_tx_buf[10] = 8'h1C; c5_tx_buf[11] = 8'h00;
                c5_tx_buf[12] = "P";   c5_tx_buf[13] = "W";
                c5_tx_buf[14] = "N";   c5_tx_buf[15] = "!";
                c5_tx_buf[16] = 8'h0D; c5_tx_buf[17] = 8'h0A;
                finalize_and_arm_c5_frame(8'h11, 8'h11, 6 + 6);
                p_phase <= 31;
              end
              31: begin
                if (ack_buf[0] == 8'h54 && ack_buf[1] == 8'h54 &&
                    ack_buf[2] == 8'h81 && ack_buf[3] == 8'h11 && rx_b == 8'h11)
                  prod_underflow_nak_ok <= 1'b1;
                c5_tx_buf[6]  = 8'h01; c5_tx_buf[7]  = 8'h00;
                c5_tx_buf[8]  = 8'h0C; c5_tx_buf[9]  = 8'hB0;
                c5_tx_buf[10] = 8'h01; c5_tx_buf[11] = 8'h00;
                c5_tx_buf[12] = 8'h1C; c5_tx_buf[13] = 8'h00; // 0x001C_0001 (> 1.75 MiB) -> NAK!
                c5_tx_buf[14] = 8'h01; c5_tx_buf[15] = 8'h00;
                finalize_and_arm_c5_frame(8'h10, 8'h12, 10);
                p_phase <= 32;
              end
              32: begin
                if (ack_buf[0] == 8'h54 && ack_buf[1] == 8'h54 &&
                    ack_buf[2] == 8'h81 && ack_buf[3] == 8'h10 && rx_b == 8'h12)
                  prod_arena_cap_nak_ok <= 1'b1;
                c5_tx_buf[6]  = 8'h01; c5_tx_buf[7]  = 8'h00;
                c5_tx_buf[8]  = 8'h0C; c5_tx_buf[9]  = 8'hB0;
                c5_tx_buf[10] = 8'h00; c5_tx_buf[11] = 8'h00;
                c5_tx_buf[12] = 8'h1C; c5_tx_buf[13] = 8'h00; // 0x001C_0000 (exact 1.75 MiB) -> ACK!
                c5_tx_buf[14] = 8'h01; c5_tx_buf[15] = 8'h00;
                finalize_and_arm_c5_frame(8'h10, 8'h13, 10);
                p_phase <= 33;
              end
              33: begin
                if (ack_buf[0] == 8'h54 && ack_buf[1] == 8'h54 &&
                    ack_buf[2] == 8'h80 && ack_buf[3] == 8'h10 && rx_b == 8'h13)
                  prod_arena_cap_ack_ok <= 1'b1;
                c5_tx_buf[6]  = 8'h00; c5_tx_buf[7]  = 8'h00;
                c5_tx_buf[8]  = 8'h80; c5_tx_buf[9]  = 8'hFF;
                c5_tx_buf[10] = 8'h1B; c5_tx_buf[11] = 8'h00; // off=0x001BFF80 + 256 -> straddle NAK!
                for (k = 0; k < C5_BURST256_LEN; k = k + 1) c5_tx_buf[12 + k] = 8'hDD;
                finalize_and_arm_c5_frame(8'h11, 8'h14, 6 + C5_BURST256_LEN);
                p_phase <= 34;
              end
              34: begin
                if (ack_buf[0] == 8'h54 && ack_buf[1] == 8'h54 &&
                    ack_buf[2] == 8'h81 && ack_buf[3] == 8'h11 && rx_b == 8'h14)
                  prod_ceil_straddle_nak_ok <= 1'b1;
                c5_tx_buf[6]  = 8'h01; c5_tx_buf[7]  = 8'h00;
                c5_tx_buf[8]  = 8'h0C; c5_tx_buf[9]  = 8'hB0;
                c5_tx_buf[10] = 8'h00; c5_tx_buf[11] = 8'h01;
                c5_tx_buf[12] = 8'h00; c5_tx_buf[13] = 8'h00;
                c5_tx_buf[14] = 8'h01; c5_tx_buf[15] = 8'h00;
                finalize_and_arm_c5_frame(8'h10, 8'h00, 10);
                p_phase <= 3;
              end
              3: begin
                if (ack_buf[0] == 8'h54 && ack_buf[1] == 8'h54 &&
                    ack_buf[2] == 8'h80 && ack_buf[3] == 8'h10 && rx_b == 8'h00)
                  prod_begin_ack_ok <= 1'b1;
                c5_tx_buf[6]  = 8'h00; c5_tx_buf[7]  = 8'h00;
                c5_tx_buf[8]  = 8'h00; c5_tx_buf[9]  = 8'h40;
                c5_tx_buf[10] = 8'h3F; c5_tx_buf[11] = 8'h00; // OOB off=0x003F_4000 -> NAK!
                for (k = 0; k < 16; k = k + 1) c5_tx_buf[12 + k] = 8'hEE;
                finalize_and_arm_c5_frame(8'h11, 8'h01, 6 + 16);
                p_phase <= 4;
              end
              4: begin
                if (ack_buf[0] == 8'h54 && ack_buf[1] == 8'h54 &&
                    ack_buf[2] == 8'h81 && ack_buf[3] == 8'h11 && rx_b == 8'h01)
                  prod_oob_nak_ok <= 1'b1;
                queue_c5_frame(8'h11, 8'h02, 6 + C5_BURST256_LEN);
                p_phase <= 5;
              end
              5: begin
                if (ack_buf[0] == 8'h54 && ack_buf[1] == 8'h54 &&
                    ack_buf[2] == 8'h80 && ack_buf[3] == 8'h11 && rx_b == 8'h02)
                  c5_burst256_ack_ok <= 1'b1;
                c5_tx_buf[6]  = 8'h01; c5_tx_buf[7]  = 8'h00;
                c5_tx_buf[8]  = 8'h0C; c5_tx_buf[9]  = 8'hB0;
                c5_tx_buf[10] = 8'h01; c5_tx_buf[11] = 8'h00;
                c5_tx_buf[12] = exp_burst256_crc16[7:0];
                c5_tx_buf[13] = exp_burst256_crc16[15:8];
                finalize_and_arm_c5_frame(8'h15, 8'h03, 8);
                p_phase <= 6;
              end
              6: begin
                if (ack_buf[0] == 8'h54 && ack_buf[1] == 8'h54 &&
                    ack_buf[2] == 8'h80 && ack_buf[3] == 8'h15 && rx_b == 8'h03)
                  prod_commit_ack_ok <= 1'b1;
                c5_tx_buf[6] = 8'd50; c5_tx_buf[7] = 8'd0; c5_tx_buf[8] = 8'd0;
                finalize_and_arm_c5_frame(8'h12, 8'h04, 3);
                p_phase <= 7;
              end
              7: begin
                if (ack_buf[0] == 8'h54 && ack_buf[1] == 8'h54 &&
                    ack_buf[2] == 8'h80 && ack_buf[3] == 8'h12 && rx_b == 8'h04)
                  prod_fl_ack_ok <= 1'b1;
                prod_wireless_turn_ok <= 1'b1;
                // Query C5_CMD_STATUS (0x20) while WIFI_PWR_EN==1; keep C5 100% SILENT before sleep (R2K8b-M1)!
                finalize_and_arm_c5_frame(8'h20, 8'h05, 0);
                p_phase <= 71;
              end
              72: begin
                if (ack_buf[0] == 8'h54 && ack_buf[1] == 8'h54 &&
                    ack_buf[2] == 8'h80 && ack_buf[3] == 8'h30 && rx_b == 8'h06)
                  prod_prepare_off_ack_ok <= 1'b1;
                p_wait_cnt <= 0;
                p_phase    <= 8;
              end
            endcase
          end else begin
            u_idx <= u_idx + 1;
          end
        end else if (p_phase == 71) begin
          telem_b[u_idx] <= rx_b;
          if (u_idx == 12) begin
            u_idx <= 0;
            if (telem_b[0] == 8'h54 && telem_b[1] == 8'h54 &&
                telem_b[2] == 8'h80 && telem_b[3] == 8'h20 && telem_b[4] == 8'h05) begin
              fw_vbat_mv       <= {telem_b[5], telem_b[6]};
              prod_stat_soc    <= telem_b[7];
              prod_stat_fl     <= telem_b[9];
              prod_stat_streak <= telem_b[11];
              prod_status_ok   <= 1'b1;
            end
            // R2K8b-M1: Do NOT send C5_CMD_PREPARE_OFF (0x30)! Keep ESP32-C5 100% SILENT so
            // ttink_x4p_reve_prod_fw must autonomously clear WIFI_PWR_EN=0, PULL_EN1=0x07,
            // INT_MASK1=0x80, RX8130_EXT=0xC0, and A1..A4=0V when entering deep sleep!
            p_wait_cnt <= 0;
            p_phase    <= 8;
          end else begin
            u_idx <= u_idx + 1;
          end
        end
      end

      // Non-UART event progression in Run D
      if (p_phase == 1) begin
        if (gt911_ok && pcal_in1_reads >= 4) begin
          p_wait_cnt <= p_wait_cnt + 1;
          if (p_wait_cnt >= 4000) begin
            gt_raw_x       <= 16'd240;
            gt_raw_y       <= 16'd620;
            gt_csize       <= 16'd24;
            gt_swipe_stage <= 1;
            gt_status_reg  <= 8'h81; // Asserts ui_in[2] TOUCH_INT HIGH!
            p_in1_snap     <= pcal_in1_reads;
            p_wait_cnt     <= 0;
            p_phase        <= 2;
          end
        end
      end else if (p_phase == 2) begin
        if (gt_swipe_stage == 0 && sd_cmd18_ok && sd_cmd12_ok &&
            epd_prod_refreshes >= 1 && !sd_pwr_on &&
            pcal_in1_reads >= (p_in1_snap + 6)) begin
          prod_fat32_turn_ok <= 1'b1;
          c5_tx_buf[6]  = 8'h01; c5_tx_buf[7]  = 8'h00;
          c5_tx_buf[8]  = 8'h0C; c5_tx_buf[9]  = 8'hB0;
          c5_tx_buf[10] = 8'h01; c5_tx_buf[11] = 8'h00;
          c5_tx_buf[12] = 8'h00; c5_tx_buf[13] = 8'h00;
          c5_tx_buf[14] = 8'h01; c5_tx_buf[15] = 8'h00;
          finalize_and_arm_c5_frame(8'h10, 8'h10, 10);
          u_idx   <= 0;
          p_phase <= 30;
        end
      end else if (p_phase == 8) begin
        p_wait_cnt <= p_wait_cnt + 1;
        if (p_wait_cnt >= 8000) begin
          if (vdd_3v3_wifi_on && !c5_sent_prepare_off)
            pre_sleep_wifi_was_on <= 1'b1;
          btn_pwr_low_reads <= 0;
          pcal_btn_pwr_n    <= 1'b0; // Press SW_PWR on PCAL6416A P1_2!
          p_phase           <= 9;
        end
      end else if (p_phase == 9) begin
        if (btn_pwr_low_reads >= 3) begin
          pcal_btn_pwr_n <= 1'b1; // Release SW_PWR -> triggers Y_TT clock-gated deep sleep!
          p_phase        <= 10;
        end
      end else if (p_phase == 10) begin
        if (!periph_pwr_on) begin
          got_slp              <= 1'b1;
          sleep_wifi_off       <= wifi_pwr_off;
          sleep_periph_off     <= 1'b1;
          sleep_ioexp_p0_zero  <= (pcal_out0[0] === 1'b0);
          sleep_touch_rst_zero <= (!touch_pwr_on) && (pcal_out0[5] === 1'b0);
          p_in1_snap           <= pcal_in1_reads;
          p_phase              <= 11;
          p_wait_cnt           <= 0;
        end
      end else if (p_phase == 11) begin
        if (sleep_ok && !periph_pwr_on && !ext_fl_cs_n && fl_oe_eff && !u_epd_buf_oe) begin
          u_epd_buf_ioff_wake_ok <= 1'b1;
        end
        if (sleep_ok && post_wake_strobe_rearm_ok && periph_pwr_on &&
            (uo_out[4] === 1'b1) && pcal_in1_reads >= (p_in1_snap + 4)) begin
          p_wait_cnt <= p_wait_cnt + 1;
          if (p_wait_cnt >= 4000) begin
            prod_done <= 1'b1;
          end
        end
      end
    end

    // ESP32-C5 UART0 TX Shifter @ 1.000 Mbps WITH HARDWARE CTS# GATING (`tt_uart_rts_n == uo_out[6]`)!
    if (!rst_n) begin
      c5_uart_tx      <= 1'b1;
      c5_tx_active    <= 1'b0;
      c5_tx_in_byte   <= 1'b0;
      c5_in_cts_stall <= 1'b0;
    end else if (c5_tx_active) begin
      if (!c5_tx_in_byte) begin
        if (c5_tx_wait > 0) begin
          c5_tx_wait <= c5_tx_wait - 1;
        end else if (c5_tx_idx < c5_tx_len) begin
          if (tt_uart_rts_n !== 1'b0) begin
            // Hardware flow-control stall: TTIHP27a uo_out[6] TT_UART_RTS_N == 1 -> pause C5 TX!
            c5_cts_stall_cycles <= c5_cts_stall_cycles + 1;
            if (!c5_in_cts_stall) begin
              c5_in_cts_stall     <= 1'b1;
              c5_cts_stall_events <= c5_cts_stall_events + 1;
            end
            c5_uart_tx <= 1'b1;
          end else begin
            c5_in_cts_stall <= 1'b0;
            c5_tx_in_byte   <= 1'b1;
            c5_tx_frame     <= {1'b1, c5_tx_buf[c5_tx_idx], 1'b0};
            c5_tx_bit       <= 0;
            c5_tx_div       <= BAUD_DIV - 1;
            c5_uart_tx      <= 1'b0;
          end
        end else begin
          c5_in_cts_stall <= 1'b0;
          c5_tx_active    <= 1'b0;
          c5_uart_tx      <= 1'b1;
        end
      end else begin
        if (c5_tx_div == 0) begin
          if (c5_tx_bit == 9) begin
            c5_tx_in_byte <= 1'b0;
            c5_tx_wait    <= (prod_mode && c5_tx_idx == 0) ? 24000 : 60;
            c5_tx_idx     <= c5_tx_idx + 1;
            c5_uart_tx    <= 1'b1;
          end else begin
            c5_tx_bit  <= c5_tx_bit + 1;
            c5_uart_tx <= c5_tx_frame[c5_tx_bit + 1];
            c5_tx_div  <= BAUD_DIV - 1;
          end
        end else c5_tx_div <= c5_tx_div - 1;
      end
    end

    // Continuous safety, R7 CS# mutex, SD1 U_EPD_BUF contention & K2 Y_TT clock-gate monitors
    if (rst_n) begin
      cs_low_cnt = (fl_cs_n === 1'b0 ? 1 : 0) + (ps_cs_n === 1'b0 ? 1 : 0) + (raw_cs2_n === 1'b0 ? 1 : 0);
      if (cs_low_cnt >= 2) r7_mutex_errs = r7_mutex_errs + 1;
      if (epd_cs_n === 1'b0 && sd_cs_n === 1'b0) demux_contention_errs = demux_contention_errs + 1;

      sd1_drv_cnt = (bus_sd_oe[1] ? 1 : 0) +
                    ((!ext_fl_cs_n && fl_oe_eff) ? 1 : 0) +
                    ((!ext_ps_cs_n && ps_oe_eff) ? 1 : 0) +
                    (u_epd_buf_oe ? 1 : 0) +
                    (sd_miso_en ? 1 : 0);
      if (sd1_drv_cnt >= 2 || (u_epd_buf_oe && !periph_pwr_on)) begin
        sd1_bus_contention_errs = sd1_bus_contention_errs + 1;
      end

      if (!periph_pwr_on && !ext_fl_cs_n && fl_oe_eff && !u_epd_buf_oe) begin
        u_epd_buf_ioff_wake_ok <= 1'b1;
      end

      // TOUCH_RST_N back-feed guard: whenever VDD_3V3_TOUCH is OFF (P0_2==0), TOUCH_RST_N (P0_5) MUST be 0!
      if ((pcal_cfg0[2] === 1'b0) && (pcal_cfg0[5] === 1'b0) &&
          (pcal_out0[2] === 1'b0) && (pcal_out0[5] === 1'b1)) begin
        touch_rst_backfeed_errs = touch_rst_backfeed_errs + 1;
      end

      if (in_wdt_win) begin
        if (uo_out[7] !== 1'b0) wdt_fl_errs = wdt_fl_errs + 1;
        if (raw_cs2_n !== 1'b1) wdt_cs2_errs = wdt_cs2_errs + 1;
      end

      if (uo_out[7] === 1'b1) fl_hi_cnt = fl_hi_cnt + 1;
      else if (uo_out[7] === 1'b0) fl_lo_cnt = fl_lo_cnt + 1;

      if (!got_boot_aa && (rx8130_fout_tog > 0 || rx8130_fout_pin !== 1'b0)) begin
        fout_tog_during_cold_boot = fout_tog_during_cold_boot + 1;
      end

      // Track true Y_TT 48 MHz gated-off sleep window (`!y_tt_out_oe` -> `clk_gated == 0`!)
      if (!y_tt_out_oe) begin
        slp_gated_off_cycles <= slp_gated_off_cycles + 1;
        if ((slp_gated_off_cycles + 1) > slp_max_gated_off_cycles)
          slp_max_gated_off_cycles <= slp_gated_off_cycles + 1;
      end else begin
        slp_gated_off_cycles <= 0;
      end

      // R1R8-M1 / R2K8-M2 / R1R8c-H1 / R2K8c-M1 / R3-8C-M1 / R5-8C-M01 / R2K8b-M1 Deep-Sleep Invariant:
      // Physical Hirose DM3NW NC switch + PCAL6416A pull guard: if card is inserted (switch OPEN) and
      // pcal_pull_en1[3] is ever disabled after PCAL init (pcal_cfg0 == 8'h00), P1_3 floats Hi-Z (1'bx)
      // -> increment p13_float_err and FAIL simulation!
      if (sys_rst_n && (pcal_cfg0 === 8'h00) && pcal_p13_floating) begin
        p13_float_err <= p13_float_err + 1;
      end
      // Whenever Y_TT 48 MHz is stopped (`tt_y_oe == 0`) AND `WIFI_PWR_EN == 0` (`wifi_pwr_off == 1`),
      // assert uo_out[4]==0 (A1=0V), tt_uart_rx_a2==0 (A2=0V), uo_out[6]==0 (A3=0V),
      // a4_tt_c5_wake_n==0 (A4=0V w/ INT_MASK1[7]==1), (INT_MASK1 & 0x08)==0x08 (P1_3 masked),
      // pcal_pull_en1==0x0F (ALWAYS enabled -> 0 floating inputs!), pcal_pull_sel1==0x07 (P1_3 100k pull-DOWN -> 0.00 uA!),
      // p13_float_err==0, and rx8130_fout_en==0 (FOUT OFF)!
      if (got_slp && !sleep_ok && (tt_y_oe === 1'b0) && wifi_pwr_off && (slp_gated_off_cycles >= 2)) begin
        if ((uo_out[4] === 1'b0) && (tt_uart_rx_a2 === 1'b0) &&
            (uo_out[6] === 1'b0) && (a4_tt_c5_wake_n === 1'b0) &&
            (pcal_int_mask1[7] === 1'b1) && ((pcal_int_mask1 & 8'h08) === 8'h08) &&
            (pcal_pull_en1 === 8'h0F) && (pcal_pull_sel1 === 8'h07) &&
            (p13_float_err == 0) &&
            (rx8130_fout_en === 1'b0)) begin
          slp_axc_zero_cyc <= slp_axc_zero_cyc + 1;
        end else begin
          slp_axc_leak_errs <= slp_axc_leak_errs + 1;
        end
      end

      if (got_slp && !sleep_ok) begin
        if ((tt_y_oe === 1'b0) && (slp_gated_off_cycles >= 2)) begin
          if (uo_out === prev_uo && uio_out === prev_uio && uio_oe === prev_oe) begin
            slp_quiet <= slp_quiet + 1;
          end else begin
            slp_pin_chg <= slp_pin_chg + 1;
          end
        end
        if ((slp_quiet >= 240) && (wake_int_n_pin === 1'b0) && (tt_y_oe === 1'b1) && (y_tt_out_oe === 1'b1)) begin
          sleep_ok               <= 1'b1;
          sleep_wifi_off         <= sleep_wifi_off && wifi_pwr_off;
          sleep_periph_off       <= sleep_periph_off && (!periph_pwr_on);
          sleep_ioexp_p0_zero    <= sleep_ioexp_p0_zero && (pcal_out0[0] === 1'b0);
          sleep_axc_zero_ok      <= (slp_axc_zero_cyc >= 240) && (slp_axc_leak_errs == 0);
          sleep_fout_off_ok      <= (slp_axc_zero_cyc >= 240) && (slp_axc_leak_errs == 0);
          sleep_pd_p13_ok        <= (slp_axc_zero_cyc >= 240) && (slp_axc_leak_errs == 0) &&
                                    (pcal_pull_en1 === 8'h0F) && (pcal_pull_sel1 === 8'h07) &&
                                    ((pcal_int_mask1 & 8'h08) === 8'h08) && (p13_float_err == 0);
          slp_woke_waiting_rearm <= 1'b1;
        end
      end else if (slp_woke_waiting_rearm) begin
        // Verify clean post-wake re-arm: uo_out[1] -> 0, uo_out[4] -> 1 (UART TX idle), & slp_clk_schmitt -> 0 BEFORE INT# releases!
        if ((uo_out[1] === 1'b0) && (uo_out[4] === 1'b1) &&
            (slp_clk_schmitt === 1'b0) && (wake_int_n_pin === 1'b0)) begin
          post_wake_strobe_rearm_ok <= 1'b1;
          slp_woke_waiting_rearm    <= 1'b0;
        end
      end
      if (sleep_ok && (pcal_pull_en1 === 8'h0F) && (pcal_pull_sel1 === 8'h0F) &&
          (pcal_int_mask1 === 8'h00) && (p13_float_err == 0)) begin
        wake_pu_p13_ok <= 1'b1;
      end
      prev_uo <= uo_out; prev_uio <= uio_out; prev_oe <= uio_oe;
    end
  end

  // ===========================================================================
  // 7. Stimulus, Fail-Fast 4096-bit Hex Load & Final Verification Summary
  // ===========================================================================
  reg [4095:0] hex_file;
  integer      hex_fd;
  integer      k, max_cyc_lim, prod_page2_errs;
  reg [15:0]   tmp_crc, ref_vec_crc;
  reg [7:0]    exp_p2_b;
  reg          psram_sd_match, psram_c5_match, psram_burst256_match, arena_burst256_match, all_ok;

  initial begin
    if (!$value$plusargs("PROD_MODE=%d", prod_mode_arg))
      void'($value$plusargs("PROD_FW=%d", prod_mode_arg));
    if ($value$plusargs("RAW_RT_DLY_NS=%f", raw_rt_dly_ns)) begin
      if (raw_rt_dly_ns > 0.0) begin
        use_dly = 1'b1;
        void'($value$plusargs("CS_SKEW_NS=%f", cs_skew_ns));
        void'($value$plusargs("SLAVE_TV_NS=%f", slave_tv_ns));
        dly_out    = raw_rt_dly_ns * 0.5;
        dly_in     = raw_rt_dly_ns * 0.5;
        dly_out_cs = dly_out + cs_skew_ns;
        slave_tv   = slave_tv_ns;
      end
    end

    if (!$value$plusargs("HEX_FILE=%s", hex_file))
      hex_file = "/usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb/fw/ttihp27a/build_reve/ttink_x4p_reve_fw.hex";

    hex_fd = $fopen(hex_file, "r");
    if (hex_fd == 0) begin
      $display("FATAL: Cannot open HEX_FILE (check path or buffer truncation): %0s", hex_file);
      $finish;
    end
    $fclose(hex_fd);
    for (k = 0; k < 65536; k = k + 1) u_flash.mem[k] = 8'hFF;
    $readmemh(hex_file, u_flash.mem);
    if ({u_flash.mem[3], u_flash.mem[2], u_flash.mem[1], u_flash.mem[0]} === 32'hFFFF_FFFF ||
        {u_flash.mem[3], u_flash.mem[2], u_flash.mem[1], u_flash.mem[0]} === 32'h0000_0000) begin
      $display("FATAL: $readmemh failed to load non-empty reset vector from HEX_FILE!");
      $finish;
    end

    // Self-check unified 0x8408 reflected CRC-16 against "123456789" == 0x906E
    ref_vec_crc = 16'hFFFF;
    ref_vec_crc = crc16_hdlc_byte(ref_vec_crc, "1");
    ref_vec_crc = crc16_hdlc_byte(ref_vec_crc, "2");
    ref_vec_crc = crc16_hdlc_byte(ref_vec_crc, "3");
    ref_vec_crc = crc16_hdlc_byte(ref_vec_crc, "4");
    ref_vec_crc = crc16_hdlc_byte(ref_vec_crc, "5");
    ref_vec_crc = crc16_hdlc_byte(ref_vec_crc, "6");
    ref_vec_crc = crc16_hdlc_byte(ref_vec_crc, "7");
    ref_vec_crc = crc16_hdlc_byte(ref_vec_crc, "8");
    ref_vec_crc = crc16_hdlc_byte(ref_vec_crc, "9");
    ref_vec_crc = ~ref_vec_crc;
    if (ref_vec_crc !== 16'h906E) begin
      $display("FATAL: CRC-16/X-25 self-check mismatch: got 0x%04h != 0x906E", ref_vec_crc);
      $finish;
    end

    // Initialize Epson RX8130CE B6 (0x32) POR state (VLF=1 cold battery attach, FSEL=00 32.768 kHz FOUT)
    for (k = 0; k < 32; k = k + 1) rx8130_regs[k] = 8'h00;
    rx8130_regs[8'h10] = 8'h45;
    rx8130_regs[8'h11] = 8'h32;
    rx8130_regs[8'h12] = 8'h14;
    rx8130_regs[8'h13] = 8'h10;
    rx8130_regs[8'h14] = 8'h24;
    rx8130_regs[8'h15] = 8'h12;
    rx8130_regs[8'h16] = 8'h26;
    rx8130_regs[8'h1C] = 8'h00; // FSEL[1:0] = 00 (32.768 kHz FOUT active)
    rx8130_regs[8'h1D] = 8'h02; // VLF = 1 -> firmware must detect & recover cleanly!
    rx8130_regs[8'h1E] = 8'h00;
    rx8130_regs[8'h1F] = 8'h20; // Firmware must clear CHGEN=0!

    gt_status_reg = 8'h00;
    for (k = 0; k < 80; k = k + 1) cw_batinfo[k] = 8'h00;

    for (k = 0; k < TILE_BYTES; k = k + 1) begin
      exp_bw_tile[k] = ((k * 37) ^ 8'hA5) & 8'hFF;
      if (prod_mode_arg == 0) u_psram.mem[k] = exp_bw_tile[k];
    end
    tmp_crc = 16'hFFFF;
    for (k = 0; k < C5_BURST256_LEN; k = k + 1) begin
      exp_burst256[k] = ((k * 71 + 29) ^ 8'h3A) & 8'hFF;
      tmp_crc         = crc16_hdlc_byte(tmp_crc, exp_burst256[k]);
    end
    exp_burst256_crc16 = ~tmp_crc;

    tmp_crc = 16'hFFFF;
    for (k = 0; k < C5_TILE_BYTES; k = k + 1) begin
      exp_c5_tile[k] = ((k * 53 + 17) ^ 8'h5C) & 8'hFF;
      tmp_crc        = crc16_hdlc_byte(tmp_crc, exp_c5_tile[k]);
    end
    exp_c5_crc16 = ~tmp_crc;

    tmp_crc = 16'hFFFF;
    for (k = 0; k < SD_READ_BYTES; k = k + 1) begin
      exp_sd_sec0[k] = ((k * 43 + 9) ^ 8'h6C) & 8'hFF;
      tmp_crc        = crc16_hdlc_byte(tmp_crc, exp_sd_sec0[k]);
    end
    exp_sd_crc16 = ~tmp_crc;

    for (k = 0; k < UC82_LUT_LEN; k = k + 1) exp_uc82_lut[k] = ((k * 19) ^ 8'h5A) & 8'hFF;

    // Cold reset (SYS_RST_N=0 clears U_TTLATCH -> ENA=0/RST_N=0, resets PCAL6416A -> R_WIFI_DEF_PU turns
    // VDD_3V3_WIFI ON -> ESP32-C5 runs S4-VULN-1 tile-17 selection with RX8130CE FOUT static 0!)
    tb_por_rst_n = 1'b1;
    #0;
    tb_por_rst_n = 1'b0;
    @(negedge clk_48m);
    repeat (12) @(posedge clk_48m);
    @(negedge clk_48m);
    tb_por_rst_n = 1'b1;

    max_cyc_lim = (prod_mode_arg != 0) ? MAX_CYC_PROD : MAX_CYC_SELFTEST;
    while ((!prod_mode && !sw_rst_recovery_ok && !got_fail && cyc < max_cyc_lim) ||
           ( prod_mode && !prod_done          && !got_fail && cyc < max_cyc_lim)) begin
      @(posedge clk_48m);
      #1;
    end
    repeat (80) @(posedge clk_48m);
    #1;

    cw2017_batinfo_ok = (cw_batinfo_wr_cnt == 80) && (cw_soc_alert_reg[7] === 1'b1) &&
                        (cw_mode_reg === 8'h00) &&
                        (cw_batinfo[0] === 8'h50) && (cw_batinfo[8] === 8'hAA) &&
                        (cw_batinfo[31] === 8'hFF) && (cw_batinfo[79] === 8'h23);

    rx8130_ok = rx8130_cal_rd_ok && rx8130_fout_32k_seen &&
                (rx8130_regs[8'h1F][5] === 1'b0) &&     // CHGEN == 0
                ((wifi_pwr_off  && (rx8130_regs[8'h1C][7:6] === 2'b11)) ||
                 (!wifi_pwr_off && (rx8130_regs[8'h1C][7:6] === 2'b00))) &&
                (rx8130_regs[8'h1D][1] === 1'b0) &&     // VLF cleared to 0
                (rx8130_regs[8'h1E][7:6] === 2'b00) &&  // TEST=0, STOP=0
                (rx8130_fout_tog >= 20);

    if (!prod_mode) begin
      psram_c5_match = 1'b1;
      for (k = 0; k < C5_TILE_BYTES; k = k + 1)
        if (u_psram.mem[64 + k] !== exp_c5_tile[k]) psram_c5_match = 1'b0;

      psram_burst256_match = 1'b1;
      arena_burst256_match = 1'b1;
      for (k = 0; k < C5_BURST256_LEN; k = k + 1) begin
        if (u_psram.mem[1024 + k] !== exp_burst256[k]) psram_burst256_match = 1'b0;
        if (u_psram.mem[PSRAM_BOOK_ARENA_OFF + 1024 + k] !== exp_burst256[k]) arena_burst256_match = 1'b0;
      end

      psram_sd_match = 1'b1;
      for (k = 0; k < SD_READ_BYTES; k = k + 1)
        if (u_psram.mem[128 + k] !== exp_sd_sec0[k]) psram_sd_match = 1'b0;

      all_ok = !got_fail && got_boot_aa && cold_boot_fout_zero_ok && (fout_tog_during_cold_boot == 0) &&
               c5_ping_ack_ok && c5_chunk_ack_ok && c5_burst256_ack_ok &&
               psram_c5_match && psram_burst256_match && arena_burst256_match &&
               pcal_init_ok && pcal_agile_ok && pcal_latched_wake_read_ok && periph_pwr_on && fl_mux_tt &&
               ssd_ok && ssd_fast_diff_ok && uc81_ok && uc82_ok && (epd_dc_errs == 0) &&
               sd_preamble74_ok && sd_cmd0_ok && sd_cmd8_ok && sd_cmd55_ok && sd_acmd41_ok &&
               sd_cmd58_ok && sd_cmd17_ok && psram_sd_match && (sd_pwr_or_mux_errs == 0) &&
               (sd_premature_cs_deassert_errs == 0) &&
               rx8130_ok && cw2017_4350_ok && cw2017_batinfo_ok && cw2017_soft_rst_ok &&
               gt_strapped_0x5d && saw_touch_int_high && gt911_ok && (i2c_proto_errs == 0) &&
               got_telem && (fw_c5_crc16 == exp_c5_crc16) && (fw_sd_crc16 == exp_sd_crc16) &&
               (fw_vbat_mv == 16'd4350) &&
               (uo6_toggles >= 4) && (c5_cts_stall_events >= 1) && (c5_cts_stall_cycles >= 40) &&
               (fl_hi_cnt > 100 && fl_lo_cnt > 100) &&
               (slp_glitch_pulses_rejected >= 1) && (ytt_sleep_entries == 1) && (ytt_async_wakes == 1) &&
               (ytt_stop_runt_width_ns >= 6.5 && ytt_stop_runt_width_ns <= 7.5) &&
               (ytt_startup_holdoff_last == YTT_STARTUP_HOLDOFF_CYC) &&
               (ytt_first_wake_width_ns >= 10.0) &&
               (slp_max_gated_off_cycles >= 480) && (slp_clk_toggles_while_gated == 0) &&
               post_wake_strobe_rearm_ok && (tt_y_oe === 1'b1) && (y_tt_out_oe === 1'b1) && (wake_int_n_pin === 1'b1) &&
               sleep_ok && sleep_wifi_off && sleep_periph_off && sleep_ioexp_p0_zero &&
               sleep_axc_zero_ok && sleep_fout_off_ok && (slp_axc_leak_errs == 0) &&
               sleep_pd_p13_ok && wake_pu_p13_ok && (p13_float_err == 0) && silent_c5_sleep_ok &&
               sleep_touch_rst_zero && (touch_rst_backfeed_errs == 0) &&
               u_epd_buf_ioff_wake_ok && (slp_pin_chg == 0) &&
               got_wdt && got_wdt_ok && wdt_reboot_ok && (wdt_fl_errs == 0) && (wdt_cs2_errs == 0) &&
               got_reve_pass && got_final_aa && sw_rst_recovery_ok &&
               (u_psram.err_pwr_off == 0) && (u_psram.err_illegal == 0) &&
               (r7_mutex_errs == 0) && (demux_contention_errs == 0) &&
               (sd1_bus_contention_errs == 0) && (xz_pad_errs == 0);
    end else begin
      arena_burst256_match = 1'b1;
      for (k = 0; k < C5_BURST256_LEN; k = k + 1)
        if (u_psram.mem[PSRAM_BOOK_ARENA_OFF + k] !== exp_burst256[k]) arena_burst256_match = 1'b0;

      prod_page2_errs = 0;
      for (k = 0; k < EPD_PLANE_BYTES; k = k + 1) begin
        exp_p2_b = (((94 * 512 + k) * 37 + 13) ^ ((94 + (k >> 9)) * 7) ^ 8'h5A) & 8'hFF;
        if (u_psram.mem[k] !== exp_p2_b)
          prod_page2_errs = prod_page2_errs + 1;
      end
      psram_c5_match       = arena_burst256_match && prod_oob_nak_ok;
      psram_burst256_match = arena_burst256_match;
      psram_sd_match       = (prod_page2_errs == 0);
      ssd_ok               = (epd_prod_refreshes >= 1) && (epd_prod_24_bytes >= 48000);
      ssd_fast_diff_ok     = ssd_fast_fc_seen && ssd_ok;
      fw_c5_crc16          = exp_burst256_crc16;
      fw_sd_crc16          = exp_sd_crc16;
      fw_dtcm_b            = 8'd176;

      all_ok = !got_fail && prod_done && got_boot_aa && cold_boot_fout_zero_ok && (fout_tog_during_cold_boot == 0) &&
               prod_underflow_begin_ok && prod_underflow_nak_ok &&
               prod_arena_cap_nak_ok && prod_arena_cap_ack_ok && prod_ceil_straddle_nak_ok &&
               prod_begin_ack_ok && prod_oob_nak_ok && c5_burst256_ack_ok && prod_commit_ack_ok &&
               prod_fl_ack_ok && prod_wireless_turn_ok && prod_fat32_turn_ok &&
               prod_status_ok && (!c5_sent_prepare_off) &&
               arena_burst256_match && (prod_page2_errs == 0) &&
               pcal_init_ok && pcal_agile_ok && pcal_latched_wake_read_ok && periph_pwr_on && fl_mux_tt &&
               ssd_ok && ssd_fast_diff_ok && epd_saw_ssd_analog_off && epd_saw_ssd_dslp && (epd_dc_errs == 0) &&
               sd_preamble74_ok && sd_cmd0_ok && sd_cmd8_ok && sd_cmd55_ok && sd_acmd41_ok &&
               sd_cmd58_ok && sd_cmd17_ok && sd_cmd18_ok && sd_cmd12_ok && (sd_pwr_or_mux_errs == 0) &&
               (sd_premature_cs_deassert_errs == 0) &&
               rx8130_ok && cw2017_4350_ok && cw2017_batinfo_ok && cw2017_soft_rst_ok &&
               gt_strapped_0x5d && saw_touch_int_high && gt911_ok && (i2c_proto_errs == 0) &&
               (fw_vbat_mv == 16'd4350) && (prod_stat_soc == 8'd100) && (prod_stat_fl == 8'd50) &&
               (prod_stat_streak == 8'd1) &&
               (uo6_toggles >= 4) && (c5_cts_stall_events >= 1) && (c5_cts_stall_cycles >= 40) &&
               (fl_hi_cnt > 100 && fl_lo_cnt > 100) &&
               (slp_glitch_pulses_rejected >= 1) && (ytt_sleep_entries == 1) && (ytt_async_wakes == 1) &&
               (ytt_stop_runt_width_ns >= 6.5 && ytt_stop_runt_width_ns <= 7.5) &&
               (ytt_startup_holdoff_last == YTT_STARTUP_HOLDOFF_CYC) &&
               (ytt_first_wake_width_ns >= 10.0) &&
               (slp_max_gated_off_cycles >= 480) && (slp_clk_toggles_while_gated == 0) &&
               post_wake_strobe_rearm_ok && (tt_y_oe === 1'b1) && (y_tt_out_oe === 1'b1) && (wake_int_n_pin === 1'b1) &&
               sleep_ok && sleep_wifi_off && sleep_periph_off && sleep_ioexp_p0_zero &&
               sleep_axc_zero_ok && sleep_fout_off_ok && (slp_axc_leak_errs == 0) &&
               sleep_pd_p13_ok && wake_pu_p13_ok && (p13_float_err == 0) && silent_c5_sleep_ok &&
               sleep_touch_rst_zero &&
               (touch_rst_backfeed_errs == 0) && u_epd_buf_ioff_wake_ok && (slp_pin_chg == 0) &&
               (u_psram.err_pwr_off == 0) && (u_psram.err_illegal == 0) &&
               (r7_mutex_errs == 0) && (demux_contention_errs == 0) &&
               (sd1_bus_contention_errs == 0) && (xz_pad_errs == 0);
    end

    $display("REVE_TIMING_CFG rt_dly_ns=%0.1f cs_skew_ns=%0.1f slave_tv_ns=%0.1f baud_bps=1000000 baud_div=%0d prod_mode=%0d",
             raw_rt_dly_ns, use_dly ? cs_skew_ns : 0.0, slave_tv, BAUD_DIV, prod_mode ? 1 : 0);
    $display("REVE_STAGE0_BOOT_IOEXP boot_aa=%b fout_boot0=%b s4_runs=%0d pcal6416a=%b agile_latch=%b periph=%b fl_mux_tt=%b",
             got_boot_aa, cold_boot_fout_zero_ok, c5_s4_boot_runs, pcal_init_ok, pcal_agile_ok, periph_pwr_on, fl_mux_tt);
    $display("REVE_STAGE1_C5_UART ping_ack=%b chunk_ack=%b burst256_ack=%b oob_nak=%b uflow_nak=%b cts_stalls=%0d cts_cyc=%0d psram_c5=%b psram_burst256=%b arena_ok=%b c5_crc16=0x%04h/0x%04h",
             prod_mode ? prod_begin_ack_ok : c5_ping_ack_ok,
             prod_mode ? prod_commit_ack_ok : c5_chunk_ack_ok,
             c5_burst256_ack_ok, prod_oob_nak_ok, prod_underflow_nak_ok,
             c5_cts_stall_events, c5_cts_stall_cycles,
             psram_c5_match, psram_burst256_match, arena_burst256_match,
             fw_c5_crc16, prod_mode ? exp_burst256_crc16 : exp_c5_crc16);
    $display("REVE_STAGE2_CS_DEMUX epd=[ssd:%b fast_diff:%b uc81:%b uc82:%b dc_err:%0d ref:%0d] sd=[pre74:%b cmd0:%b cmd8:%b acmd41:%b cmd58:%b cmd17:%b cmd18:%b cmd12:%b psram:%b crc16:0x%04h/0x%04h pwr_err:%0d cs_err:%0d] demux_err=%0d",
             ssd_ok, ssd_fast_diff_ok, uc81_ok, uc82_ok, epd_dc_errs, epd_prod_refreshes,
             sd_preamble74_ok, sd_cmd0_ok, sd_cmd8_ok, sd_acmd41_ok, sd_cmd58_ok,
             sd_cmd17_ok, sd_cmd18_ok, sd_cmd12_ok, psram_sd_match,
             fw_sd_crc16, exp_sd_crc16, sd_pwr_or_mux_errs, sd_premature_cs_deassert_errs, demux_contention_errs);
    $display("REVE_STAGE3_SENSORS_MIXEDSIG i2c=[starts:%0d rx8130ce:%b fout32k_tog:%0d cw2017_4350:%b batinfo80:%b soft_rst:%b gt911:%b strap5d:%b touch_ui2:%b errs:%0d] vbat_cw_mv=%0d uo6_tog=%0d fl_hi=%0d fl_lo=%0d",
             i2c_starts, rx8130_ok, rx8130_fout_tog, cw2017_4350_ok, cw2017_batinfo_ok, cw2017_soft_rst_ok,
             gt911_ok, gt_strapped_0x5d, saw_touch_int_high, i2c_proto_errs,
             fw_vbat_mv, uo6_toggles, fl_hi_cnt, fl_lo_cnt);
    if (!prod_mode) begin
      $display("REVE_STAGE4_WFE_WDT slp_ok=%b quiet=%0d pin_chg=%0d glitch_rej=%0d runt_ns=%0.1f holdoff_cyc=%0d ytt_off_cyc=%0d clk_tog_slp=%0d rearm_ok=%b pcal_wake=%b wifi_off=%b axc_0v=%b slp_fout_off=%b slp_pd_p13=%b wake_pu_p13=%b p13_float_err=%0d silent_c5_sleep_ok=%b axc_leak_err=%0d periph_off=%b ioexp_p0=%b touch_rst_low=%b epd_buf_ioff=%b wdt_ok=%b reboot=%b wdt_fl_err=%0d wdt_cs2_err=%0d pass=%b aa=%b sw_rst_rec=%b",
               sleep_ok, slp_quiet, slp_pin_chg, slp_glitch_pulses_rejected, ytt_stop_runt_width_ns, ytt_startup_holdoff_last,
               slp_max_gated_off_cycles, slp_clk_toggles_while_gated, post_wake_strobe_rearm_ok, pcal_latched_wake_read_ok,
               sleep_wifi_off, sleep_axc_zero_ok, sleep_fout_off_ok, sleep_pd_p13_ok, wake_pu_p13_ok, p13_float_err, silent_c5_sleep_ok,
               slp_axc_leak_errs,
               sleep_periph_off, ~sleep_ioexp_p0_zero, sleep_touch_rst_zero, u_epd_buf_ioff_wake_ok,
               got_wdt_ok, wdt_reboot_ok, wdt_fl_errs, wdt_cs2_errs, got_reve_pass, got_final_aa, sw_rst_recovery_ok);
    end else begin
      $display("[PROD_FW_SUMMARY] slp_ok=%b quiet=%0d pin_chg=%0d glitch_rej=%0d runt_ns=%0.1f holdoff_cyc=%0d ytt_off_cyc=%0d clk_tog_slp=%0d rearm_ok=%b pcal_wake=%b wifi_off=%b axc_0v=%b slp_fout_off=%b slp_pd_p13=%b wake_pu_p13=%b p13_float_err=%0d silent_c5_sleep_ok=%b axc_leak_err=%0d periph_off=%b ioexp_p0=%b touch_rst_low=%b epd_buf_ioff=%b fat32_turn=%b wireless_turn=%b fl_50pct=%b ceil_1p75m_nak=%b status_soc=%0d fast_streak=%0d wdt_fl_err=%0d wdt_cs2_err=%0d prod_lifecycle_ok=%b",
               sleep_ok, slp_quiet, slp_pin_chg, slp_glitch_pulses_rejected, ytt_stop_runt_width_ns, ytt_startup_holdoff_last,
               slp_max_gated_off_cycles, slp_clk_toggles_while_gated, post_wake_strobe_rearm_ok, pcal_latched_wake_read_ok,
               sleep_wifi_off, sleep_axc_zero_ok, sleep_fout_off_ok, sleep_pd_p13_ok, wake_pu_p13_ok, p13_float_err, silent_c5_sleep_ok,
               slp_axc_leak_errs,
               sleep_periph_off, ~sleep_ioexp_p0_zero, sleep_touch_rst_zero, u_epd_buf_ioff_wake_ok,
               prod_fat32_turn_ok, prod_wireless_turn_ok, prod_fl_ack_ok,
               (prod_arena_cap_nak_ok && prod_arena_cap_ack_ok && prod_ceil_straddle_nak_ok),
               prod_stat_soc, prod_stat_streak, wdt_fl_errs, wdt_cs2_errs, all_ok);
    end
    $display("REVE_SAFETY psram=[eb:%0d w38:%0d pwr_err:%0d ill:%0d] r7_mutex_err=%0d demux_err=%0d sd1_contention_err=%0d sd_cs_err=%0d touch_rst_err=%0d p13_float_err=%0d xz_err=%0d dtcm_b=%0d dut_cyc=%0d total_cyc=%0d",
             u_psram.txns_eb, u_psram.txns_38, u_psram.err_pwr_off, u_psram.err_illegal,
             r7_mutex_errs, demux_contention_errs, sd1_bus_contention_errs,
             sd_premature_cs_deassert_errs, touch_rst_backfeed_errs, p13_float_err, xz_pad_errs, fw_dtcm_b, dut_cyc, cyc);
    $display("RESULT TTINK_X4P_REVE_COSIM %s clk_mhz=48.0 baud_mbps=1.000 vbat_cw_mv=%0d uo6_tog=%0d c5_crc16=0x%04h sd_crc16=0x%04h dtcm_b=%0d total_cyc=%0d",
             all_ok ? "PASS" : "FAIL", fw_vbat_mv, uo6_toggles, fw_c5_crc16, fw_sd_crc16, fw_dtcm_b, cyc);
    $finish;
  end
