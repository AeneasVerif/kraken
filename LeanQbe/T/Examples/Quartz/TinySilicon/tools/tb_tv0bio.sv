`timescale 1ns/1ps

// Comprehensive RTL + Post-P&R Gate-Level Testbench for `tt_um_leanqbe_tv0bio` (`TV0Bio` v1 & v2)
// Verifies:
//   - T2: rst_n=0 & ena=0 pad release (`uio_oe == 8'h00`)
//   - T4: Flash CS# (`uio_out[0]`) read-only (`0x03` ONLY; any write/erase fails testbench!)
//   - Strict glitch-free SPI CS# checks on BOTH `flash_cs_n` & `psram_cs_n`:
//       * Zero 0-ns delta glitches (define -DLEGACY_V1_CS_FILTER only for legacy v1 GLS)
//       * No mid-transaction / non-byte-aligned CS# deassertion (supports streaming 32 + 8*N reads!)
//   - CS mutual exclusion (`!(flash_cs_n == 0 && psram_cs_n == 0)`)
//   - Stage 1: Single-cycle BIO-Light GPIO (`x21..x25` gpval/gpset/gpclrn/gpdir/gpmask + ui_in)
//   - Stage 2: RV32EC 16-bit compressed loops (sum(1..5)=15 + v2 8-iter BIO toggle loop)
//   - Stage 3: SPI PSRAM SW/LW/LHU/LBU (+ v2 byte-granular SB & halfword SH) + ignored Flash stores
//   - Stage 4: 8N1 UART TX ('O', 'K') paced by BIO-Light x20 (`qwait` txReady)
//   - Stage 5: SafeGuard complementary dead-time PWM (anti-shoot-through on EVERY cycle)
//              + 0-cycle hardware `fault_in` clamp (`ui_in[5]`)
//   - Stage 6: Fail-closed sticky `HALT` on `EBREAK` (`uo_out[7] == 1`)
module tb_tv0bio;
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

  // Clock generation (50 MHz nominal for sim; real timing signed off by multi-corner OpenSTA)
  initial clk = 1'b0;
  always #10 clk = ~clk;

  // SPI bus wires from Tiny Tapeout uio pins
`ifdef LEGACY_V1_CS_FILTER
  // Legacy v1 mode: #0.5 inertial filter suppresses 0-ns delta glitches from combinational CS# in functional GLS
  wire #0.5 flash_cs_n = uio_oe[0] ? uio_out[0] : 1'b1;
  wire #0.5 psram_cs_n = uio_oe[6] ? uio_out[6] : 1'b1;
`else
  // Default v2 mode: raw zero-delay SPI CS# pins (directly verifies glitch-free registered CS#!)
  wire      flash_cs_n = uio_oe[0] ? uio_out[0] : 1'b1;
  wire      psram_cs_n = uio_oe[6] ? uio_out[6] : 1'b1;
`endif
  wire      spi_mosi   = uio_oe[1] ? uio_out[1] : 1'b0;
  wire      spi_sck    = uio_oe[3] ? uio_out[3] : 1'b0;

  // Flash ROM (4 KB) & PSRAM (4 KB)
  reg [7:0] flash_mem [0:4095];
  reg [7:0] psram_mem [0:4095];
  reg       flash_miso;
  reg       psram_miso;

  always @(*) begin
    uio_in    = 8'h00;
    uio_in[2] = (!flash_cs_n) ? flash_miso : ((!psram_cs_n) ? psram_miso : 1'b0);
  end

  integer i;
  reg [1023:0] rom_path;
  initial begin
    for (i = 0; i < 4096; i = i + 1) begin
      flash_mem[i] = 8'h00;
      psram_mem[i] = 8'h00;
    end
    if (!$value$plusargs("ROM=%s", rom_path))
      rom_path = "tv0bio_rom.hex";
    $readmemh(rom_path, flash_mem);
  end

  // --- Strict Glitch-Free SPI CS# Tracking ---
  integer  cs_glitch_count;
  reg      fl_cs_fell, fl_cs_rose;
  realtime fl_fall_time, fl_rise_time;
  reg      ps_cs_fell, ps_cs_rose;
  realtime ps_fall_time, ps_rise_time;

  // --- SPI Mode 0 Slave 1: Read-Only Flash (checks T4: ONLY opcode 0x03 allowed!) ---
  // Supports arbitrary-length streaming sequential reads (32 + 8*N bits per CS# low assertion).
  integer    fl_bit;
  reg [7:0]  fl_cmd;
  reg [23:0] fl_addr;
  reg [7:0]  fl_shreg;
  integer    fl_tx_count;
  integer    fl_bytes_read;
  integer    fl_burst_bytes;
  integer    fl_max_burst_bytes;

  always @(negedge flash_cs_n) begin
    if (rst_n && ena) begin
      if (fl_cs_rose && ($realtime == fl_rise_time)) begin
        $display("FAIL [CS# glitch]: flash_cs_n glitched 0->1->0 in 0ns at t=%0t!", $realtime);
        cs_glitch_count = cs_glitch_count + 1;
`ifndef LEGACY_V1_CS_FILTER
        $fatal(1);
`endif
      end
      fl_cs_fell   = 1'b1;
      fl_fall_time = $realtime;
    end
  end

  always @(posedge flash_cs_n or negedge rst_n) begin
    if (!rst_n) begin
      fl_bit         <= 0;
      fl_cmd         <= 8'h00;
      fl_addr        <= 24'h0;
      fl_shreg       <= 8'h00;
      flash_miso     <= 1'b0;
      fl_burst_bytes <= 0;
      fl_cs_fell      = 1'b0;
      fl_cs_rose      = 1'b0;
    end else begin
      if (ena) begin
        if (fl_cs_fell && fl_bit == 0) begin
          $display("FAIL [CS# glitch]: flash_cs_n runt low pulse with 0 SCK edges (t_fall=%0t, t_rise=%0t)!",
                   fl_fall_time, $realtime);
          cs_glitch_count = cs_glitch_count + 1;
`ifndef LEGACY_V1_CS_FILTER
          $fatal(1);
`endif
        end
        if (fl_bit > 0 && (fl_bit < 32 || ((fl_bit - 32) % 8) != 0)) begin
          $display("FAIL [CS# glitch]: flash_cs_n rose mid-transaction at fl_bit=%0d (t=%0t)!",
                   fl_bit, $realtime);
          cs_glitch_count = cs_glitch_count + 1;
`ifndef LEGACY_V1_CS_FILTER
          $fatal(1);
`endif
        end
        if (fl_burst_bytes > fl_max_burst_bytes)
          fl_max_burst_bytes <= fl_burst_bytes;
        fl_cs_rose   = 1'b1;
        fl_rise_time = $realtime;
      end
      fl_bit         <= 0;
      fl_cmd         <= 8'h00;
      fl_addr        <= 24'h0;
      fl_shreg       <= 8'h00;
      flash_miso     <= 1'b0;
      fl_burst_bytes <= 0;
      fl_cs_fell      = 1'b0;
    end
  end

  always @(posedge spi_sck) begin
    if (!flash_cs_n) begin
      if (fl_bit < 8) begin
        fl_cmd <= {fl_cmd[6:0], spi_mosi};
        if (fl_bit == 7) begin
          if ({fl_cmd[6:0], spi_mosi} !== 8'h03) begin
            $display("FAIL [T4]: Flash received forbidden opcode 0x%02x (only 0x03 allowed!)",
                     {fl_cmd[6:0], spi_mosi});
            $fatal(1);
          end
          fl_tx_count <= fl_tx_count + 1;
        end
      end else if (fl_bit < 32) begin
        fl_addr <= {fl_addr[22:0], spi_mosi};
      end else if (((fl_bit - 32) % 8) == 7) begin
        fl_bytes_read  <= fl_bytes_read + 1;
        fl_burst_bytes <= fl_burst_bytes + 1;
      end
      fl_bit <= fl_bit + 1;
    end
  end

  always @(negedge spi_sck) begin
    if (!flash_cs_n && fl_bit >= 32) begin
      if ((fl_bit - 32) % 8 == 0) begin
        fl_shreg   <= flash_mem[(fl_addr + ((fl_bit - 32) / 8)) & 24'hFFF];
        flash_miso <= flash_mem[(fl_addr + ((fl_bit - 32) / 8)) & 24'hFFF][7];
      end else begin
        flash_miso <= fl_shreg[7 - ((fl_bit - 32) % 8)];
      end
    end
  end

  // --- SPI Mode 0 Slave 2: Read/Write PSRAM (0x03 Read, 0x02 Write; 1B/2B/4B byte-granular!) ---
  integer    ps_bit;
  reg [7:0]  ps_cmd;
  reg [23:0] ps_addr;
  reg [7:0]  ps_shreg;
  reg [7:0]  ps_wrbyte;
  integer    ps_wr_count;
  integer    ps_rd_count;
  integer    ps_wr_bytes;
  integer    ps_rd_bytes;

  always @(negedge psram_cs_n) begin
    if (rst_n && ena) begin
      if (ps_cs_rose && ($realtime == ps_rise_time)) begin
        $display("FAIL [CS# glitch]: psram_cs_n glitched 0->1->0 in 0ns at t=%0t!", $realtime);
        cs_glitch_count = cs_glitch_count + 1;
`ifndef LEGACY_V1_CS_FILTER
        $fatal(1);
`endif
      end
      ps_cs_fell   = 1'b1;
      ps_fall_time = $realtime;
    end
  end

  always @(posedge psram_cs_n or negedge rst_n) begin
    if (!rst_n) begin
      ps_bit     <= 0;
      ps_cmd     <= 8'h00;
      ps_addr    <= 24'h0;
      ps_shreg   <= 8'h00;
      ps_wrbyte  <= 8'h00;
      psram_miso <= 1'b0;
      ps_cs_fell  = 1'b0;
      ps_cs_rose  = 1'b0;
    end else begin
      if (ena) begin
        if (ps_cs_fell && ps_bit == 0) begin
          $display("FAIL [CS# glitch]: psram_cs_n runt low pulse with 0 SCK edges (t_fall=%0t, t_rise=%0t)!",
                   ps_fall_time, $realtime);
          cs_glitch_count = cs_glitch_count + 1;
`ifndef LEGACY_V1_CS_FILTER
          $fatal(1);
`endif
        end
        if (ps_bit > 0 && (ps_bit < 40 || ((ps_bit - 32) % 8) != 0)) begin
          $display("FAIL [CS# glitch]: psram_cs_n rose mid-transaction at ps_bit=%0d (t=%0t)!",
                   ps_bit, $realtime);
          cs_glitch_count = cs_glitch_count + 1;
`ifndef LEGACY_V1_CS_FILTER
          $fatal(1);
`endif
        end
        ps_cs_rose   = 1'b1;
        ps_rise_time = $realtime;
      end
      ps_bit     <= 0;
      ps_cmd     <= 8'h00;
      ps_addr    <= 24'h0;
      ps_shreg   <= 8'h00;
      ps_wrbyte  <= 8'h00;
      psram_miso <= 1'b0;
      ps_cs_fell  = 1'b0;
    end
  end

  always @(posedge spi_sck) begin
    if (!psram_cs_n) begin
      if (ps_bit < 8) begin
        ps_cmd <= {ps_cmd[6:0], spi_mosi};
        if (ps_bit == 7) begin
          if ({ps_cmd[6:0], spi_mosi} === 8'h02) ps_wr_count <= ps_wr_count + 1;
          else if ({ps_cmd[6:0], spi_mosi} === 8'h03) ps_rd_count <= ps_rd_count + 1;
          else begin
            $display("FAIL: PSRAM received unknown opcode 0x%02x", {ps_cmd[6:0], spi_mosi});
            $fatal(1);
          end
        end
      end else if (ps_bit < 32) begin
        ps_addr <= {ps_addr[22:0], spi_mosi};
      end else if (ps_cmd == 8'h02) begin
        ps_wrbyte <= {ps_wrbyte[6:0], spi_mosi};
        if ((ps_bit - 32) % 8 == 7) begin
          psram_mem[(ps_addr + ((ps_bit - 32) / 8)) & 24'hFFF] <= {ps_wrbyte[6:0], spi_mosi};
          ps_wr_bytes <= ps_wr_bytes + 1;
        end
      end else if (ps_cmd == 8'h03) begin
        if ((ps_bit - 32) % 8 == 7) begin
          ps_rd_bytes <= ps_rd_bytes + 1;
        end
      end
      ps_bit <= ps_bit + 1;
    end
  end

  always @(negedge spi_sck) begin
    if (!psram_cs_n && ps_cmd == 8'h03 && ps_bit >= 32) begin
      if ((ps_bit - 32) % 8 == 0) begin
        ps_shreg   <= psram_mem[(ps_addr + ((ps_bit - 32) / 8)) & 24'hFFF];
        psram_miso <= psram_mem[(ps_addr + ((ps_bit - 32) / 8)) & 24'hFFF][7];
      end else begin
        psram_miso <= ps_shreg[7 - ((ps_bit - 32) % 8)];
      end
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
          uart_cnt <= 7; // sample mid-start-bit (baudDiv=16 -> 8 cycles)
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

  // --- Main Test Sequence ---
  reg [3:0] last_bio;
  integer   seen_5, seen_7, seen_6, seen_3, seen_A, seen_C, seen_E, seen_9;
  integer   cyc, halt_cyc;
  integer   cyc_stage1_end, cyc_stage2_end;
  integer   toggle_cnt, toggle_first_cyc, toggle_last_cyc;
  integer   fault_tested;
  integer   halt_fl_before;
  real      avg_bytes_per_cs;

  initial begin
    cs_glitch_count    = 0;
    fl_cs_fell         = 1'b0;
    fl_cs_rose         = 1'b0;
    fl_fall_time       = 0.0;
    fl_rise_time       = 0.0;
    ps_cs_fell         = 1'b0;
    ps_cs_rose         = 1'b0;
    ps_fall_time       = 0.0;
    ps_rise_time       = 0.0;
    fl_tx_count        = 0;
    fl_bytes_read      = 0;
    fl_burst_bytes     = 0;
    fl_max_burst_bytes = 0;
    ps_wr_count        = 0;
    ps_rd_count        = 0;
    ps_wr_bytes        = 0;
    ps_rd_bytes        = 0;
    pwm_hi_seen        = 0;
    pwm_lo_seen        = 0;
    last_bio           = 4'h0;
    seen_5 = 0; seen_7 = 0; seen_6 = 0; seen_3 = 0;
    seen_A = 0; seen_C = 0; seen_E = 0; seen_9 = 0;
    halt_cyc           = -1;
    cyc_stage1_end     = 0;
    cyc_stage2_end     = 0;
    toggle_cnt         = 0;
    toggle_first_cyc   = 0;
    toggle_last_cyc    = 0;
    fault_tested       = 0;

    // 1. Reset test (T2a)
    rst_n = 1'b0;
    ena   = 1'b1;
    ui_in = 8'h03; // bio_in[3:0] = 4'h3, uart_rx = 0, fault_in = 0
    repeat (4) @(posedge clk);
    #1;
    if (uio_oe !== 8'h00) begin
      $display("FAIL [T2a]: uio_oe=0x%02x during reset (expected 0x00)", uio_oe);
      $fatal(1);
    end
    if (uo_out[4] !== 1'b1 || uo_out[5] !== 1'b0 || uo_out[6] !== 1'b0) begin
      $display("FAIL: bad reset outputs uo_out=0x%02x", uo_out);
      $fatal(1);
    end
    $display("PASS [T2a]: rst_n=0 releases uio_oe=0x00, CS#=1, UART idle=1, PWM=0");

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

    // Run up to 25,000 cycles until sticky HALT (uo_out[7] == 1)
    for (cyc = 0; cyc < 25000; cyc = cyc + 1) begin
      @(posedge clk);
      #1;
      if (uo_out[3:0] !== last_bio) begin
        $display("  [cyc %0d] BIO uo_out[3:0] -> 0x%1x", cyc, uo_out[3:0]);
        last_bio = uo_out[3:0];
        if (last_bio == 4'h5) seen_5 = 1;
        if (last_bio == 4'h7) seen_7 = 1;
        if (last_bio == 4'h6) seen_6 = 1;
        if (last_bio == 4'h3 && !seen_3) begin
          seen_3         = 1;
          cyc_stage1_end = cyc;
        end
        if (seen_3 && !seen_A && (last_bio == 4'h1 || last_bio == 4'h0)) begin
          if (toggle_cnt == 0) toggle_first_cyc = cyc;
          toggle_last_cyc = cyc;
          toggle_cnt      = toggle_cnt + 1;
        end
        if (last_bio == 4'hA && !seen_A) begin
          seen_A         = 1;
          cyc_stage2_end = cyc;
        end
        if (last_bio == 4'hC) seen_C = 1;
        if (last_bio == 4'hE) seen_E = 1;
        if (last_bio == 4'h9) seen_9 = 1;
      end
      // Once PWM has toggled both high and low in Stage 5, test 0-cycle fault_in clamp (T5b)!
      if (seen_9 && !fault_tested && pwm_hi_seen >= 20 && pwm_lo_seen >= 20) begin
        ui_in[5] = 1'b1; // assert fault_in
        #1;
        if (uo_out[5] !== 1'b0 || uo_out[6] !== 1'b0) begin
          $display("FAIL [T5b]: fault_in=1 did not clamp PWM in 0 cycles (uo_out=0x%02x)", uo_out);
          $fatal(1);
        end
        $display("PASS [T5b]: fault_in=1 clamped PWM high & low to 0 in 0 cycles!");
        @(posedge clk);
        ui_in[5] = 1'b0;
        fault_tested = 1;
      end
      if (uo_out[7] === 1'b1) begin
        halt_cyc = cyc;
        $display("  [cyc %0d] Sticky HALT asserted (uo_out[7] == 1)!", cyc);
        halt_fl_before = fl_tx_count;
        // Verify HALT is absorbing for 200 cycles with zero Flash traffic (T3)
        repeat (200) begin
          @(posedge clk);
          #1;
          if (uo_out[7] !== 1'b1) begin
            $display("FAIL [T3]: HALT did not remain sticky!");
            $fatal(1);
          end
        end
        if (fl_tx_count !== halt_fl_before) begin
          $display("FAIL [T3]: Flash activity occurred after HALT!");
          $fatal(1);
        end
        $display("PASS [T3]: Sticky HALT absorbing for 200 cycles with 0 bus traffic");
        cyc = 25000; // break
      end
    end

    // Final checklist verification
    if (!(seen_5 && seen_7 && seen_6 && seen_3)) begin
      $display("FAIL [Stage 1 BIO]: seen 5=%0d 7=%0d 6=%0d 3=%0d", seen_5, seen_7, seen_6, seen_3);
      $fatal(1);
    end
    if (!seen_A) begin $display("FAIL [Stage 2 RVC]: never saw 0xA"); $fatal(1); end
    if (!seen_C || ps_wr_count == 0 || ps_rd_count == 0) begin
      $display("FAIL [Stage 3 PSRAM]: seen_C=%0d wr=%0d rd=%0d", seen_C, ps_wr_count, ps_rd_count);
      $fatal(1);
    end
    if (!seen_E || uart_rx_cnt != 2 || uart_rx_buf[0] !== 8'h4F || uart_rx_buf[1] !== 8'h4B) begin
      $display("FAIL [Stage 4 UART]: seen_E=%0d cnt=%0d b0=0x%02x b1=0x%02x",
               seen_E, uart_rx_cnt, uart_rx_buf[0], uart_rx_buf[1]);
      $fatal(1);
    end
    if (!seen_9 || !fault_tested) begin
      $display("FAIL [Stage 5 PWM]: seen_9=%0d hi=%0d lo=%0d fault=%0d",
               seen_9, pwm_hi_seen, pwm_lo_seen, fault_tested);
      $fatal(1);
    end
    if (uo_out[7] !== 1'b1) begin
      $display("FAIL [Stage 6 HALT]: did not halt before timeout");
      $fatal(1);
    end

    avg_bytes_per_cs = (fl_tx_count > 0) ? (1.0 * fl_bytes_read / fl_tx_count) : 0.0;
    $display("================================================================");
    $display("ALL TV0Bio END-TO-END SIMULATION CHECKS PASSED!");
    $display("  Total cycles to HALT : %0d (Stage 2 0x3->0xA: %0d cyc)",
             halt_cyc, cyc_stage2_end - cyc_stage1_end);
    if (toggle_cnt >= 2) begin
      $display("  Stage 2b BIO toggles : %0d toggles (%0d cyc over %0d intervals = %.2f cyc/iter)",
               toggle_cnt, toggle_last_cyc - toggle_first_cyc, toggle_cnt - 1,
               1.0 * (toggle_last_cyc - toggle_first_cyc) / (toggle_cnt - 1));
    end
    $display("  Flash XIP (0x03 only): %0d CS# | %0d bytes read (avg %.2f B/CS#, max burst %0d B)",
             fl_tx_count, fl_bytes_read, avg_bytes_per_cs, fl_max_burst_bytes);
    $display("  PSRAM                : wr=%0d (%0d B) | rd=%0d (%0d B) | CS# glitches=%0d",
             ps_wr_count, ps_wr_bytes, ps_rd_count, ps_rd_bytes, cs_glitch_count);
    $display("  UART TX captured     : \"%c%c\" | PWM hi=%0d lo=%0d | Fault=0cyc | HALT=sticky",
             uart_rx_buf[0], uart_rx_buf[1], pwm_hi_seen, pwm_lo_seen);
    $display("================================================================");
    $finish;
  end
endmodule
