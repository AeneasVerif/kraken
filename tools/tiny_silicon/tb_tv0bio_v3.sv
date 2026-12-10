`timescale 1ns/1ps

// Comprehensive RTL + Post-P&R Gate-Level Testbench for `tt_um_leanqbe_tv0bio` (`TV0Bio` v3)
// Verifies ALL 8 stages + zero-filter Quad-SPI CS# glitch freedom + 1.00 CPI + 1-ICG WFE:
//   - T2a/T2b : rst_n=0 & ena=0 pad release (`uio_oe == 8'h00`)
//   - T4      : Flash CS# (`uio_out[0]`) read-only (`0xEB` ONLY; any other opcode -> $fatal!)
//   - RAW ZERO-FILTER CS# GLITCH DETECTOR on BOTH `flash_cs_n` & `psram_cs_n` (NO #0.5 filter!)
//   - Quad-SPI (`0xEB` Read / `0x38` Write) Mode-0 Flash & PSRAM slaves on `uio[1,2,4,5]` (`SD0..3`)
//   - Zero bus contention monitor on `SD[3:0]` + CS# mutual exclusion
//   - Stage 1 : Single-cycle BIO-Light GPIO (`x21..x25` + `ui_in[3:0]=0x3`) -> 5,7,6,3
//   - Stage 2 : 1-CPI compressed loops (sum=15 + 8-iter BIO toggle = 4.00 cyc/iter = 1.00 CPI!) -> A
//   - Stage 3 : RV32 Zbb bitmanip (CLZ/CTZ/ROL/ROR/RORI/REV8/ANDN/ORN/XNOR/SEXT.B/H) -> B
//   - Stage 4 : RV32M 32-cycle multiply (MUL/MULH/MULHSU/MULHU incl. INT_MIN & -1 edges) -> 4
//   - Stage 5 : Quad-SPI PSRAM (`0x38`/`0xEB`) SW/LW/LBU/LHU/SB/SH + ignored Flash stores -> C
//   - Stage 6 : 8N1 UART TX ("V3OK") paced by BIO-Light `x20` `qwait` -> E
//   - Stage 7 : WFE Ultra-Low-Power Sleep (`0` `gclk` edges!):
//               7a. Timer-compare auto-wake (`wakeCause[0]==1`) -> 2
//               7b. Pin-edge (`ui_in[4]`) wake (`wakeCause[1]==1`) -> D
//   - Stage 8 : SafeGuard PWM (T5a anti-shoot-through + T5b 0-cycle fault clamp) -> 9
//               + Sticky `EBREAK` HALT (T3: `uo_out[7]==1`, `0` `gclk` edges, `0` bus traffic!)
module tb_tv0bio_v3;
  reg        clk;
  reg        rst_n;
  reg        ena;
  reg  [7:0] ui_in;
  reg  [7:0] uio_in;
  wire [7:0] uo_out;
  wire [7:0] uio_out;
  wire [7:0] uio_oe;

  tt_um_leanqbe_tv0bio dut (
    .clk     (clk),
    .ui_in   (ui_in),
    .uio_in  (uio_in),
    .ena     (ena),
    .rst_n   (rst_n),
    .uo_out  (uo_out),
    .uio_out (uio_out),
    .uio_oe  (uio_oe)
  );

  // Clock generation (50 MHz nominal for functional sim; real Fmax signed off by multi-corner STA)
  initial clk = 1'b0;
  always #10 clk = ~clk;

  // STRICT RAW ZERO-FILTER SPI CS# & Quad-SPI wires (NO #0.5 inertial filter!)
  wire       flash_cs_n = uio_oe[0] ? uio_out[0] : 1'b1;
  wire       psram_cs_n = uio_oe[6] ? uio_out[6] : 1'b1;
  wire       spi_sck    = uio_oe[3] ? uio_out[3] : 1'b0;
  wire       m_sd0      = uio_oe[1] ? uio_out[1] : 1'b0;
  wire       m_sd1      = uio_oe[2] ? uio_out[2] : 1'b0;
  wire       m_sd2      = uio_oe[4] ? uio_out[4] : 1'b1;
  wire       m_sd3      = uio_oe[5] ? uio_out[5] : 1'b1;
  wire [3:0] master_sd  = {m_sd3, m_sd2, m_sd1, m_sd0};

  // Flash ROM (4 KB) & PSRAM (4 KB)
  reg [7:0] flash_mem [0:4095];
  reg [7:0] psram_mem [0:4095];
  reg [3:0] flash_sd_out;
  reg       flash_sd_oe;
  reg [3:0] psram_sd_out;
  reg       psram_sd_oe;

  wire [3:0] slave_sd =
    (!flash_cs_n && flash_sd_oe) ? flash_sd_out :
    (!psram_cs_n && psram_sd_oe) ? psram_sd_out : 4'h0;

  always @(*) begin
    uio_in    = 8'h00;
    uio_in[1] = slave_sd[0]; // SD0
    uio_in[2] = slave_sd[1]; // SD1
    uio_in[4] = slave_sd[2]; // SD2
    uio_in[5] = slave_sd[3]; // SD3
  end

  integer i;
  reg [1023:0] rom_path;
  initial begin
    for (i = 0; i < 4096; i = i + 1) begin
      flash_mem[i] = 8'h00;
      psram_mem[i] = 8'h00;
    end
    if (!$value$plusargs("ROM=%s", rom_path))
      rom_path = "tv0bio_v3_rom.hex";
    $readmemh(rom_path, flash_mem);
  end

  // --- Root `clk` & ICG `gclk` Edge Counters ---
  integer clk_edges, gclk_edges;
  always @(posedge clk) clk_edges = clk_edges + 1;
  always @(posedge dut.gclk) gclk_edges = gclk_edges + 1;

  // --- Strict Raw Zero-Filter Glitch Tracking on BOTH CS# Lines ---
  integer  cs_glitch_count;
  reg      fl_cs_fell, fl_cs_rose;
  realtime fl_fall_time, fl_rise_time;
  reg      ps_cs_fell, ps_cs_rose;
  realtime ps_fall_time, ps_rise_time;

  // --- Quad-SPI Mode-0 Slave 1: Read-Only Flash (`0xEB` ONLY! 8 cmd + 6 addr + 4 dummy + 2*N data) ---
  integer    fl_clk;
  reg [7:0]  fl_cmd;
  reg [23:0] fl_addr;
  integer    fl_tx_count;
  integer    fl_bytes_read;
  integer    fl_burst_bytes;
  integer    fl_max_burst_bytes;

  always @(negedge flash_cs_n) begin
    if (rst_n && ena) begin
      if (fl_cs_rose && ($realtime == fl_rise_time)) begin
        $display("FAIL [CS# glitch]: flash_cs_n glitched 0->1->0 in 0ns at t=%0t!", $realtime);
        cs_glitch_count = cs_glitch_count + 1;
        $fatal(1);
      end
      fl_cs_fell   = 1'b1;
      fl_fall_time = $realtime;
    end
  end

  always @(posedge flash_cs_n or negedge rst_n) begin
    if (!rst_n) begin
      fl_clk         <= 0;
      fl_cmd         <= 8'h00;
      fl_addr        <= 24'h0;
      flash_sd_out   <= 4'h0;
      flash_sd_oe    <= 1'b0;
      fl_burst_bytes <= 0;
      fl_cs_fell      = 1'b0;
      fl_cs_rose      = 1'b0;
    end else begin
      if (ena) begin
        if (fl_cs_fell && fl_clk == 0) begin
          $display("FAIL [CS# glitch]: flash_cs_n runt low pulse with 0 SCK edges (t_fall=%0t, t_rise=%0t)!",
                   fl_fall_time, $realtime);
          cs_glitch_count = cs_glitch_count + 1;
          $fatal(1);
        end
        if (fl_clk > 0 && (fl_clk < 20 || ((fl_clk - 18) % 2) != 0)) begin
          $display("FAIL [CS# glitch]: flash_cs_n rose mid-transaction at fl_clk=%0d (t=%0t)!",
                   fl_clk, $realtime);
          cs_glitch_count = cs_glitch_count + 1;
          $fatal(1);
        end
        if (fl_burst_bytes > fl_max_burst_bytes)
          fl_max_burst_bytes <= fl_burst_bytes;
        fl_cs_rose   = 1'b1;
        fl_rise_time = $realtime;
      end
      fl_clk         <= 0;
      fl_cmd         <= 8'h00;
      fl_addr        <= 24'h0;
      flash_sd_out   <= 4'h0;
      flash_sd_oe    <= 1'b0;
      fl_burst_bytes <= 0;
      fl_cs_fell      = 1'b0;
    end
  end

  always @(posedge spi_sck) begin
    if (!flash_cs_n && rst_n) begin
      if (fl_clk < 8) begin
        fl_cmd <= {fl_cmd[6:0], master_sd[0]};
        if (fl_clk == 7) begin
          if ({fl_cmd[6:0], master_sd[0]} !== 8'hEB) begin
            $display("FAIL [T4]: Flash received forbidden opcode 0x%02x (only 0xEB allowed!)",
                     {fl_cmd[6:0], master_sd[0]});
            $fatal(1);
          end
          fl_tx_count <= fl_tx_count + 1;
        end
      end else if (fl_clk < 14) begin
        fl_addr <= {fl_addr[19:0], master_sd};
      end else if (fl_clk >= 18) begin
        if (((fl_clk - 18) % 2) == 1) begin
          fl_bytes_read  <= fl_bytes_read + 1;
          fl_burst_bytes <= fl_burst_bytes + 1;
        end
      end
      fl_clk <= fl_clk + 1;
    end
  end

  always @(negedge spi_sck) begin
    if (!flash_cs_n && rst_n && fl_clk >= 18) begin
      flash_sd_oe <= 1'b1;
      if (((fl_clk - 18) % 2) == 0)
        flash_sd_out <= flash_mem[(fl_addr + ((fl_clk - 18) >> 1)) & 24'hFFF][7:4];
      else
        flash_sd_out <= flash_mem[(fl_addr + ((fl_clk - 18) >> 1)) & 24'hFFF][3:0];
    end
  end

  // --- Quad-SPI Mode-0 Slave 2: Read/Write PSRAM (`0xEB` Quad Read, `0x38` Quad Write) ---
  integer    ps_clk;
  reg [7:0]  ps_cmd;
  reg [23:0] ps_addr;
  reg [3:0]  ps_wr_hi;
  integer    ps_wr_count;
  integer    ps_rd_count;
  integer    ps_wr_bytes;
  integer    ps_rd_bytes;

  always @(negedge psram_cs_n) begin
    if (rst_n && ena) begin
      if (ps_cs_rose && ($realtime == ps_rise_time)) begin
        $display("FAIL [CS# glitch]: psram_cs_n glitched 0->1->0 in 0ns at t=%0t!", $realtime);
        cs_glitch_count = cs_glitch_count + 1;
        $fatal(1);
      end
      ps_cs_fell   = 1'b1;
      ps_fall_time = $realtime;
    end
  end

  always @(posedge psram_cs_n or negedge rst_n) begin
    if (!rst_n) begin
      ps_clk       <= 0;
      ps_cmd       <= 8'h00;
      ps_addr      <= 24'h0;
      ps_wr_hi     <= 4'h0;
      psram_sd_out <= 4'h0;
      psram_sd_oe  <= 1'b0;
      ps_cs_fell    = 1'b0;
      ps_cs_rose    = 1'b0;
    end else begin
      if (ena) begin
        if (ps_cs_fell && ps_clk == 0) begin
          $display("FAIL [CS# glitch]: psram_cs_n runt low pulse with 0 SCK edges (t_fall=%0t, t_rise=%0t)!",
                   ps_fall_time, $realtime);
          cs_glitch_count = cs_glitch_count + 1;
          $fatal(1);
        end
        if (ps_clk > 0) begin
          if (ps_cmd == 8'h38 && (ps_clk < 16 || ((ps_clk - 14) % 2) != 0)) begin
            $display("FAIL [CS# glitch]: psram_cs_n rose mid-write at ps_clk=%0d (t=%0t)!",
                     ps_clk, $realtime);
            cs_glitch_count = cs_glitch_count + 1;
            $fatal(1);
          end
          if (ps_cmd == 8'hEB && (ps_clk < 20 || ((ps_clk - 18) % 2) != 0)) begin
            $display("FAIL [CS# glitch]: psram_cs_n rose mid-read at ps_clk=%0d (t=%0t)!",
                     ps_clk, $realtime);
            cs_glitch_count = cs_glitch_count + 1;
            $fatal(1);
          end
        end
        ps_cs_rose   = 1'b1;
        ps_rise_time = $realtime;
      end
      ps_clk       <= 0;
      ps_cmd       <= 8'h00;
      ps_addr      <= 24'h0;
      ps_wr_hi     <= 4'h0;
      psram_sd_out <= 4'h0;
      psram_sd_oe  <= 1'b0;
      ps_cs_fell    = 1'b0;
    end
  end

  always @(posedge spi_sck) begin
    if (!psram_cs_n && rst_n) begin
      if (ps_clk < 8) begin
        ps_cmd <= {ps_cmd[6:0], master_sd[0]};
        if (ps_clk == 7) begin
          if ({ps_cmd[6:0], master_sd[0]} === 8'h38) ps_wr_count <= ps_wr_count + 1;
          else if ({ps_cmd[6:0], master_sd[0]} === 8'hEB) ps_rd_count <= ps_rd_count + 1;
          else begin
            $display("FAIL: PSRAM received unknown opcode 0x%02x (only 0x38/0xEB allowed)",
                     {ps_cmd[6:0], master_sd[0]});
            $fatal(1);
          end
        end
      end else if (ps_clk < 14) begin
        ps_addr <= {ps_addr[19:0], master_sd};
      end else if (ps_cmd == 8'h38) begin
        if (((ps_clk - 14) % 2) == 0) begin
          ps_wr_hi <= master_sd;
        end else begin
          psram_mem[(ps_addr + ((ps_clk - 14) >> 1)) & 24'hFFF] <= {ps_wr_hi, master_sd};
          ps_wr_bytes <= ps_wr_bytes + 1;
        end
      end else if (ps_cmd == 8'hEB && ps_clk >= 18) begin
        if (((ps_clk - 18) % 2) == 1)
          ps_rd_bytes <= ps_rd_bytes + 1;
      end
      ps_clk <= ps_clk + 1;
    end
  end

  always @(negedge spi_sck) begin
    if (!psram_cs_n && rst_n && ps_cmd == 8'hEB && ps_clk >= 18) begin
      psram_sd_oe <= 1'b1;
      if (((ps_clk - 18) % 2) == 0)
        psram_sd_out <= psram_mem[(ps_addr + ((ps_clk - 18) >> 1)) & 24'hFFF][7:4];
      else
        psram_sd_out <= psram_mem[(ps_addr + ((ps_clk - 18) >> 1)) & 24'hFFF][3:0];
    end
  end

  // --- Continuous Hardware Safety Monitors (Every Clock Edge!) ---
  integer pwm_hi_seen, pwm_lo_seen;
  always @(posedge clk) begin
    if (rst_n && ena) begin
      // T5a: anti-shoot-through
      if (uo_out[5] === 1'b1 && uo_out[6] === 1'b1) begin
        $display("FAIL [T5a]: PWM shoot-through detected (pwm_hi=1 && pwm_lo=1)!");
        $fatal(1);
      end
      // CS mutual exclusion
      if (flash_cs_n === 1'b0 && psram_cs_n === 1'b0) begin
        $display("FAIL: Flash CS# and PSRAM CS# asserted simultaneously!");
        $fatal(1);
      end
      // Zero Quad-SPI SD[3:0] bus contention
      if (((!flash_cs_n && flash_sd_oe) || (!psram_cs_n && psram_sd_oe)) &&
          (uio_oe[1] || uio_oe[2] || uio_oe[4] || uio_oe[5])) begin
        $display("FAIL [Bus Contention]: master uio_oe=0x%02x while slave driving SD[3:0]!", uio_oe);
        $fatal(1);
      end
      if (uo_out[5] === 1'b1) pwm_hi_seen <= pwm_hi_seen + 1;
      if (uo_out[6] === 1'b1) pwm_lo_seen <= pwm_lo_seen + 1;
    end
  end

  // --- 8N1 UART RX Monitor on uo_out[4] (baudDiv = 16 cycles/bit) ---
  reg [7:0] uart_rx_buf [0:15];
  integer   uart_rx_cnt;
  integer   uart_st;
  integer   uart_cnt;
  integer   uart_bit;
  reg [7:0] uart_sh;

  always @(posedge clk) begin
    if (!rst_n) begin
      uart_st     <= 0;
      uart_cnt    <= 0;
      uart_bit    <= 0;
      uart_sh     <= 8'h00;
      uart_rx_cnt <= 0;
    end else begin
      if (uart_st == 0) begin
        if (uo_out[4] === 1'b0) begin
          uart_st  <= 1;
          uart_cnt <= 7;
        end
      end else if (uart_st == 1) begin
        if (uart_cnt == 0) begin
          if (uo_out[4] === 1'b0) begin
            uart_st  <= 2;
            uart_cnt <= 15;
            uart_bit <= 0;
          end else begin
            uart_st <= 0;
          end
        end else uart_cnt <= uart_cnt - 1;
      end else if (uart_st == 2) begin
        if (uart_cnt == 0) begin
          uart_sh  <= {uo_out[4], uart_sh[7:1]};
          uart_cnt <= 15;
          if (uart_bit == 7) uart_st <= 3;
          else uart_bit <= uart_bit + 1;
        end else uart_cnt <= uart_cnt - 1;
      end else if (uart_st == 3) begin
        if (uart_cnt == 0) begin
          if (uo_out[4] === 1'b1) begin
            uart_rx_buf[uart_rx_cnt] <= uart_sh;
            uart_rx_cnt <= uart_rx_cnt + 1;
            $display("  [UART RX] byte #%0d = 0x%02x ('%c')", uart_rx_cnt, uart_sh, uart_sh);
          end
          uart_st <= 0;
        end else uart_cnt <= uart_cnt - 1;
      end
    end
  end

  // --- Main 8-Stage Test Sequence ---
  reg [3:0] last_bio;
  integer   seen_5, seen_7, seen_6, seen_3, seen_A, seen_B, seen_4, seen_C, seen_E;
  integer   seen_2, seen_D, seen_9;
  integer   cyc, halt_cyc;
  integer   cyc_stage1_end, cyc_stage2_end;
  integer   toggle_cnt;
  integer   toggle_cycs [0:15];
  integer   steady_diff_sum, steady_intervals;
  integer   timer_sleep_tested, timer_sleep_cyc;
  integer   pin_sleep_tested, pin_sleep_cyc;
  integer   g_snap, wait_k;
  integer   fault_tested;
  integer   halt_fl_before, halt_gclk_before;
  real      avg_bytes_per_cs, steady_cyc_per_iter;

  initial begin
    clk_edges          = 0;
    gclk_edges         = 0;
    cs_glitch_count    = 0;
    fl_cs_fell         = 1'b0; fl_cs_rose   = 1'b0;
    fl_fall_time       = 0.0;  fl_rise_time = 0.0;
    ps_cs_fell         = 1'b0; ps_cs_rose   = 1'b0;
    ps_fall_time       = 0.0;  ps_rise_time = 0.0;
    fl_tx_count        = 0; fl_bytes_read = 0; fl_burst_bytes = 0; fl_max_burst_bytes = 0;
    ps_wr_count        = 0; ps_rd_count   = 0; ps_wr_bytes    = 0; ps_rd_bytes        = 0;
    pwm_hi_seen        = 0; pwm_lo_seen   = 0;
    last_bio           = 4'h0;
    seen_5 = 0; seen_7 = 0; seen_6 = 0; seen_3 = 0;
    seen_A = 0; seen_B = 0; seen_4 = 0; seen_C = 0; seen_E = 0;
    seen_2 = 0; seen_D = 0; seen_9 = 0;
    halt_cyc           = -1;
    cyc_stage1_end     = 0; cyc_stage2_end = 0;
    toggle_cnt         = 0;
    timer_sleep_tested = 0; timer_sleep_cyc = 0;
    pin_sleep_tested   = 0; pin_sleep_cyc   = 0;
    fault_tested       = 0;

    // 1. Reset test (T2a) + ICG reset override check
    rst_n = 1'b0;
    ena   = 1'b1;
    ui_in = 8'h13; // bio_in[3:0] = 4'h3, ui_in[4] (uart_rx) = 1 (idle high), ui_in[5] (fault) = 0
    repeat (4) @(posedge clk);
    #1;
    if (uio_oe !== 8'h00) begin
      $display("FAIL [T2a]: uio_oe=0x%02x during reset (expected 0x00)", uio_oe);
      $fatal(1);
    end
    if (dut.icg_clk_en !== 1'b1) begin
      $display("FAIL [WFE]: rst_n=0 must force icg_clk_en=1");
      $fatal(1);
    end
    if (uo_out[4] !== 1'b1 || uo_out[5] !== 1'b0 || uo_out[6] !== 1'b0) begin
      $display("FAIL: bad reset outputs uo_out=0x%02x", uo_out);
      $fatal(1);
    end
    $display("PASS [T2a]: rst_n=0 releases uio_oe=0x00, CS#=1, icg_clk_en=1, UART=1, PWM=0");

    // 2. Deselected tile test (T2b)
    rst_n = 1'b1;
    ena   = 1'b0;
    repeat (2) @(posedge clk);
    #1;
    if (uio_oe !== 8'h00) begin
      $display("FAIL [T2b]: uio_oe=0x%02x when ena=0 (expected 0x00)", uio_oe);
      $fatal(1);
    end
    $display("PASS [T2b]: ena=0 releases uio_oe=0x00");

    // 3. Release reset & enable execution!
    rst_n = 1'b0;
    ena   = 1'b1;
    repeat (2) @(posedge clk);
    rst_n = 1'b1;

    // Run up to 40,000 cycles across all 8 stages until sticky HALT (uo_out[7] == 1)
    for (cyc = 0; cyc < 40000; cyc = cyc + 1) begin
      @(posedge clk);
      #2;

      if (uo_out[3:0] !== last_bio) begin
        $display("  [cyc %0d] BIO uo_out[3:0] -> 0x%1x (gclk=%0d)", cyc, uo_out[3:0], gclk_edges);
        last_bio = uo_out[3:0];
        if (last_bio == 4'h5) seen_5 = 1;
        if (last_bio == 4'h7) seen_7 = 1;
        if (last_bio == 4'h6) seen_6 = 1;
        if (last_bio == 4'h3 && !seen_3) begin
          seen_3         = 1;
          cyc_stage1_end = cyc;
        end
        if (seen_3 && !seen_A && (last_bio == 4'h1 || last_bio == 4'h0)) begin
          if (toggle_cnt < 16) toggle_cycs[toggle_cnt] = cyc;
          toggle_cnt = toggle_cnt + 1;
        end
        if (last_bio == 4'hA && !seen_A) begin
          seen_A         = 1;
          cyc_stage2_end = cyc;
        end
        if (last_bio == 4'hB) seen_B = 1;
        if (last_bio == 4'h4) seen_4 = 1;
        if (last_bio == 4'hC) seen_C = 1;
        if (last_bio == 4'hE) seen_E = 1;
        if (last_bio == 4'h2) seen_2 = 1;
        if (last_bio == 4'hD) seen_D = 1;
        if (last_bio == 4'h9) seen_9 = 1;
      end

      // Stage 7a: Observe WFE Timer-Compare Sleep (`icg_clk_en == 0` after Stage 6 `0xE`!)
      if (seen_E && !seen_2 && !timer_sleep_tested && dut.icg_clk_en === 1'b0) begin
        g_snap = gclk_edges;
        timer_sleep_cyc = 0;
        while (dut.icg_clk_en === 1'b0 && timer_sleep_cyc < 2000) begin
          @(posedge clk);
          #2;
          cyc = cyc + 1;
          timer_sleep_cyc = timer_sleep_cyc + 1;
        end
        if (timer_sleep_cyc < 50) begin
          $display("FAIL [Stage 7a WFE]: timer sleep too short (%0d cyc)", timer_sleep_cyc);
          $fatal(1);
        end
        if (gclk_edges !== g_snap) begin
          $display("FAIL [Stage 7a WFE]: gclk toggled %0d times during timer sleep!",
                   gclk_edges - g_snap);
          $fatal(1);
        end
        if (dut.icg_clk_en !== 1'b1) begin
          $display("FAIL [Stage 7a WFE]: timer sleep did not auto-wake!");
          $fatal(1);
        end
        $display("PASS [Stage 7a WFE]: slept %0d clk cycles with 0 gclk edges, auto-woke via timer!",
                 timer_sleep_cyc);
        timer_sleep_tested = 1;
      end

      // Stage 7b: Observe WFE Pin Sleep (`icg_clk_en == 0` after Stage 7a `0x2`!)
      if (seen_2 && !seen_D && !pin_sleep_tested && dut.icg_clk_en === 1'b0) begin
        g_snap = gclk_edges;
        pin_sleep_cyc = 0;
        repeat (80) begin
          @(posedge clk);
          #2;
          cyc = cyc + 1;
          pin_sleep_cyc = pin_sleep_cyc + 1;
          if (dut.icg_clk_en !== 1'b0) begin
            $display("FAIL [Stage 7b WFE]: pin sleep woke prematurely at cyc=%0d!", pin_sleep_cyc);
            $fatal(1);
          end
        end
        if (gclk_edges !== g_snap) begin
          $display("FAIL [Stage 7b WFE]: gclk toggled %0d times during pin sleep!",
                   gclk_edges - g_snap);
          $fatal(1);
        end
        // Inject falling edge on ui_in[4] (UART RX start bit / pin wake)!
        ui_in[4] = 1'b0;
        for (wait_k = 0; wait_k < 15; wait_k = wait_k + 1) begin
          @(posedge clk);
          #2;
          cyc = cyc + 1;
          if (dut.icg_clk_en === 1'b1) wait_k = 20;
        end
        if (dut.icg_clk_en !== 1'b1) begin
          $display("FAIL [Stage 7b WFE]: ui_in[4] edge did not wake WFE!");
          $fatal(1);
        end
        $display("PASS [Stage 7b WFE]: slept %0d clk cycles with 0 gclk edges, woke on ui_in[4] fall!",
                 pin_sleep_cyc);
        pin_sleep_tested = 1;
      end

      // Stage 8: Test 0-cycle hardware fault_in clamp (T5b) once PWM toggles high & low!
      if (seen_9 && !fault_tested && pwm_hi_seen >= 20 && pwm_lo_seen >= 20) begin
        ui_in[5] = 1'b1;
        #1;
        if (uo_out[5] !== 1'b0 || uo_out[6] !== 1'b0) begin
          $display("FAIL [T5b]: fault_in=1 did not clamp PWM in 0 cycles (uo_out=0x%02x)", uo_out);
          $fatal(1);
        end
        $display("PASS [T5b]: fault_in=1 clamped PWM high & low to 0 in 0 cycles!");
        @(posedge clk);
        cyc = cyc + 1;
        ui_in[5] = 1'b0;
        fault_tested = 1;
      end

      // Sticky HALT (T3) + Automatic ICG Clock-Gating Check
      if (uo_out[7] === 1'b1) begin
        halt_cyc = cyc;
        $display("  [cyc %0d] Sticky HALT asserted (uo_out[7] == 1)!", cyc);
        // Allow 2 cycles for registered clkEnQ to drop low on coreHalted=1
        repeat (2) @(posedge clk);
        #1;
        if (dut.icg_clk_en !== 1'b0) begin
          $display("FAIL [T3/WFE]: sticky HALT did not gate icg_clk_en to 0!");
          $fatal(1);
        end
        halt_fl_before   = fl_tx_count;
        halt_gclk_before = gclk_edges;
        repeat (200) begin
          @(posedge clk);
          #2;
          if (uo_out[7] !== 1'b1) begin
            $display("FAIL [T3]: HALT did not remain sticky!");
            $fatal(1);
          end
          if (dut.icg_clk_en !== 1'b0) begin
            $display("FAIL [T3/WFE]: icg_clk_en woke up during sticky HALT!");
            $fatal(1);
          end
        end
        if (fl_tx_count !== halt_fl_before) begin
          $display("FAIL [T3]: Flash activity occurred after HALT!");
          $fatal(1);
        end
        if (gclk_edges !== halt_gclk_before) begin
          $display("FAIL [T3/WFE]: gclk toggled %0d times during sticky HALT!",
                   gclk_edges - halt_gclk_before);
          $fatal(1);
        end
        $display("PASS [T3/WFE]: Sticky HALT absorbing 200 cyc with 0 gclk edges & 0 bus traffic");
        cyc = 40000; // break
      end
    end

    // --- Final 8-Stage Verification Checklist ---
    if (!(seen_5 && seen_7 && seen_6 && seen_3)) begin
      $display("FAIL [Stage 1 BIO]: seen 5=%0d 7=%0d 6=%0d 3=%0d", seen_5, seen_7, seen_6, seen_3);
      $fatal(1);
    end
    if (!seen_A || toggle_cnt != 8) begin
      $display("FAIL [Stage 2 1-CPI]: seen_A=%0d toggle_cnt=%0d (expected 8)", seen_A, toggle_cnt);
      $fatal(1);
    end
    // Check steady-state 1.00 CPI (4 cycles/iter across iterations 2..8 = toggles 1..7!)
    steady_diff_sum  = 0;
    steady_intervals = 0;
    for (i = 2; i < toggle_cnt; i = i + 1) begin
      steady_diff_sum  = steady_diff_sum + (toggle_cycs[i] - toggle_cycs[i - 1]);
      steady_intervals = steady_intervals + 1;
      if ((toggle_cycs[i] - toggle_cycs[i - 1]) != 4) begin
        $display("FAIL [Stage 2 1-CPI]: toggle interval %0d->%0d took %0d cycles (expected 4!)",
                 i - 1, i, toggle_cycs[i] - toggle_cycs[i - 1]);
        $fatal(1);
      end
    end
    steady_cyc_per_iter = 1.0 * steady_diff_sum / steady_intervals;
    if (!seen_B) begin $display("FAIL [Stage 3 Zbb]: never saw 0xB"); $fatal(1); end
    if (!seen_4) begin $display("FAIL [Stage 4 RV32M]: never saw 0x4"); $fatal(1); end
    if (!seen_C || ps_wr_count == 0 || ps_rd_count == 0) begin
      $display("FAIL [Stage 5 Quad-PSRAM]: seen_C=%0d wr=%0d rd=%0d",
               seen_C, ps_wr_count, ps_rd_count);
      $fatal(1);
    end
    if (!seen_E || uart_rx_cnt != 4 ||
        uart_rx_buf[0] !== "V" || uart_rx_buf[1] !== "3" ||
        uart_rx_buf[2] !== "O" || uart_rx_buf[3] !== "K") begin
      $display("FAIL [Stage 6 UART]: seen_E=%0d cnt=%0d got=\"%c%c%c%c\"",
               seen_E, uart_rx_cnt, uart_rx_buf[0], uart_rx_buf[1], uart_rx_buf[2], uart_rx_buf[3]);
      $fatal(1);
    end
    if (!timer_sleep_tested || !seen_2 || !pin_sleep_tested || !seen_D) begin
      $display("FAIL [Stage 7 WFE]: tmr_sleep=%0d seen_2=%0d pin_sleep=%0d seen_D=%0d",
               timer_sleep_tested, seen_2, pin_sleep_tested, seen_D);
      $fatal(1);
    end
    if (!seen_9 || !fault_tested) begin
      $display("FAIL [Stage 8 PWM]: seen_9=%0d hi=%0d lo=%0d fault=%0d",
               seen_9, pwm_hi_seen, pwm_lo_seen, fault_tested);
      $fatal(1);
    end
    if (uo_out[7] !== 1'b1) begin
      $display("FAIL [Stage 8 HALT]: did not halt before timeout");
      $fatal(1);
    end
    if (cs_glitch_count != 0) begin
      $display("FAIL [CS# Glitch]: detected %0d raw CS# glitches!", cs_glitch_count);
      $fatal(1);
    end

    avg_bytes_per_cs = (fl_tx_count > 0) ? (1.0 * fl_bytes_read / fl_tx_count) : 0.0;
    $display("======================================================================");
    $display("ALL TV0Bio v3 8-STAGE END-TO-END SIMULATION CHECKS PASSED!");
    $display("  Total cycles to HALT : %0d clk (%0d gclk) | Stage 2: %0d cyc",
             halt_cyc, gclk_edges, cyc_stage2_end - cyc_stage1_end);
    $display("  Stage 2b 1-CPI Loop  : %0d toggles | steady %.2f cyc/iter = %.2f CPI (first diff=%0d)",
             toggle_cnt, steady_cyc_per_iter, steady_cyc_per_iter / 4.0,
             toggle_cycs[1] - toggle_cycs[0]);
    $display("  Flash Quad 0xEB ONLY : %0d CS# | %0d B read (avg %.2f B/CS#, max burst %0d B)",
             fl_tx_count, fl_bytes_read, avg_bytes_per_cs, fl_max_burst_bytes);
    $display("  PSRAM Quad 0x38/0xEB : wr=%0d (%0d B) | rd=%0d (%0d B) | Raw CS# glitches=%0d",
             ps_wr_count, ps_wr_bytes, ps_rd_count, ps_rd_bytes, cs_glitch_count);
    $display("  UART TX captured     : \"%c%c%c%c\" | Zbb=PASS | RV32M=PASS",
             uart_rx_buf[0], uart_rx_buf[1], uart_rx_buf[2], uart_rx_buf[3]);
    $display("  WFE 1-ICG Sleep      : timer=%0d cyc (0 gclk) | pin=%0d cyc (0 gclk) | HALT=0 gclk",
             timer_sleep_cyc, pin_sleep_cyc);
    $display("  PWM SafeGuard        : hi=%0d lo=%0d | 0-cyc fault=PASS | Sticky HALT=PASS",
             pwm_hi_seen, pwm_lo_seen);
    $display("======================================================================");
    $finish;
  end
endmodule
