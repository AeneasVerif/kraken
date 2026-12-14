`timescale 1ns/1ps
// =============================================================================
// Hardened Pass-5BC External-Pin BIO-PIO / EXTI / qwaitClr / WFE TB
// (`tb_biopio_exti_hard.sv`, 7 Scenarios including qwaitClr across I-Cache miss,
//  icFreeze=1, 0x77E straddle, 2-cycle AON pulse wake, W1C capture, and 1-cycle
//  fault wake during deep WFE sleep).
// =============================================================================
module tb_biopio_exti_hard;
  reg        clk   = 1'b0;
  reg        rst_n = 1'b0;
  reg        ena   = 1'b1;
  reg  [7:0] ui_in_drv = 8'h92; // [7:6]=2'b10 (bootPort=10), [5]=0 (no fault), [4,1]=1 (UART idle)
  reg  [7:0] uio_in    = 8'hFF;
  wire [7:0] uo_out, uio_out, uio_oe;
  wire [7:0] ui_in;

  always #10.0 clk = ~clk; // 50 MHz

  wire flash_cs_n = uo_out[0];
  wire spi_sck    = uo_out[1];
  wire spi_mosi   = uo_out[3];

  reg [7:0]  flash_mem [0:4095];
  reg        flash_miso = 1'b0;
  integer    fl_cnt = 0, fl_bit = 0;
  reg [7:0]  fl_cmd = 8'h00, fl_byte = 8'h00;
  reg [23:0] fl_addr = 24'h0;

  assign ui_in = {ui_in_drv[7:1], flash_miso};

  always @(posedge flash_cs_n or negedge rst_n) begin
    if (!rst_n || flash_cs_n) begin
      fl_cnt     <= 0;
      flash_miso <= 1'b0;
    end
  end

  always @(posedge spi_sck) if (rst_n && !flash_cs_n) begin
    if (fl_cnt < 8) begin
      fl_cmd <= {fl_cmd[6:0], spi_mosi};
      fl_cnt <= fl_cnt + 1;
    end else if (fl_cmd == 8'h03) begin
      if (fl_cnt < 32) fl_addr <= {fl_addr[22:0], spi_mosi};
      fl_cnt <= fl_cnt + 1;
    end
  end

  always @(negedge spi_sck) if (rst_n && !flash_cs_n) begin
    if (fl_cmd == 8'h03 && fl_cnt >= 32) begin
      fl_bit     = (fl_cnt - 32) % 8;
      fl_byte    = flash_mem[(fl_addr + (fl_cnt - 32) / 8) & 12'hFFF];
      flash_miso <= fl_byte[7 - fl_bit];
    end else begin
      flash_miso <= 1'b0;
    end
  end

  tt_um_tv0bio_harvard u_dut (
`ifdef USE_POWER_PINS
    .VPWR   (1'b1),
    .VGND   (1'b0),
`endif
    .ui_in  (ui_in),
    .uo_out (uo_out),
    .uio_in (uio_in),
    .uio_out(uio_out),
    .uio_oe (uio_oe),
    .ena    (ena),
    .clk    (clk),
    .rst_n  (rst_n)
  );

`ifdef USE_SDF
  reg [8*512-1:0] sdf_file;
  initial begin
    if ($value$plusargs("SDF_FILE=%s", sdf_file)) begin
      $display("[TB-BIOPIO] Annotating SDF: %0s", sdf_file);
      $sdf_annotate(sdf_file, u_dut);
    end
  end
`endif

  // UART TX Receiver on uo_out[4] (baudDiv = 8 cyc/bit, 8N1)
  reg        uart_rx_busy = 1'b0;
  integer    uart_cnt     = 0, uart_bit = 0;
  reg  [7:0] uart_sh      = 8'h00, uart_byte = 8'h00;
  reg        uart_got     = 1'b0, uart_tx_prev = 1'b1;

  integer cyc = 0, errs = 0;
  reg s1_pass = 0, s2_pass = 0, s3_pass = 0, s4_pass = 0, s5_pass = 0;
  reg s6_pass = 0, s7_pass = 0, all_done = 0;

  reg        s1_in_burst   = 1'b0, s1_last_b9 = 1'b1, s1_b0_checked = 1'b0;
  integer    s1_toggles    = 0, s1_min_width = 999, s1_cur_width = 0;
  reg        s3_injected   = 1'b0;
  integer    s3_inj_age    = 0;
  reg  [3:0] sched_kind    = 4'd0;
  integer    sched_age     = 0;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    uart_got <= 1'b0;

    if (!rst_n) begin
      uart_rx_busy <= 1'b0;
      uart_tx_prev <= 1'b1;
    end else begin
      if (!uart_rx_busy) begin
        if (uart_tx_prev === 1'b1 && uo_out[4] === 1'b0) begin
          uart_rx_busy <= 1'b1; uart_cnt <= 4; uart_bit <= 0;
        end
      end else begin
        if (uart_cnt == 0) begin
          if (uart_bit == 0) begin
            if (uo_out[4] !== 1'b0) uart_rx_busy <= 1'b0;
            else begin uart_bit <= 1; uart_cnt <= 7; end
          end else if (uart_bit <= 8) begin
            uart_sh[uart_bit - 1] <= uo_out[4];
            uart_bit <= uart_bit + 1; uart_cnt <= 7;
          end else begin
            uart_rx_busy <= 1'b0; uart_got <= 1'b1; uart_byte <= uart_sh;
          end
        end else uart_cnt <= uart_cnt - 1;
      end
      uart_tx_prev <= uo_out[4];

      // Scenario 1 BIO-9 1-cycle BCLK burst monitor
      if (uo_out[7:6] === 2'b01) begin
        if (!s1_in_burst) begin
          s1_in_burst <= 1'b1; s1_last_b9 <= uo_out[5]; s1_cur_width <= 1;
        end else if (uo_out[5] !== s1_last_b9) begin
          s1_toggles <= s1_toggles + 1;
          if (s1_cur_width < s1_min_width) s1_min_width <= s1_cur_width;
          s1_last_b9 <= uo_out[5]; s1_cur_width <= 1;
        end else s1_cur_width <= s1_cur_width + 1;
      end else if (s1_in_burst) begin
        s1_in_burst <= 1'b0;
        $display("[S1 BIO-9 BURST] cyc=%0d toggles=%0d min_pulse_cyc=%0d", cyc, s1_toggles, s1_min_width);
        if (s1_toggles < 5 || s1_min_width != 1) begin
          $display("[FAIL S1] BIO-9 1-cycle BCLK burst mismatch!"); errs <= errs + 1;
        end
      end

      // Scenario 3 EXTI injection during 8-cycle M8Slim MUL
      if (!s3_injected && uo_out[7:6] === 2'b10) begin
        s3_injected <= 1'b1; s3_inj_age <= 1; uio_in <= 8'hDB;
        $display("[S3 EXTI] cyc=%0d T+0 drive uio_in=0xDB (extiTrig=0x24)", cyc);
      end else if (s3_injected && s3_inj_age == 1) begin
        s3_inj_age <= 2; uio_in <= 8'h7E;
        $display("[S3 EXTI] cyc=%0d T+1 mutate uio_in=0x7E (extiTrig=0x81)", cyc);
      end else if (s3_injected && s3_inj_age == 2 && uo_out[7:6] === 2'b11) begin
        s3_inj_age <= 3; uio_in <= 8'hFF;
        $display("[S3 EXTI] cyc=%0d ISR marker 2'b11 -> release uio_in=0xFF", cyc);
      end

      // Scheduled stimuli for Scenarios 4..7
      if (sched_kind != 4'd0) begin
        sched_age <= sched_age + 1;
        case (sched_kind)
          4'd1: if (sched_age == 40) begin ui_in_drv[3] <= 1'b1; sched_kind <= 4'd0; end
          4'd2: begin
            if (sched_age == 30) ui_in_drv[3] <= 1'b0;
            else if (sched_age == 80) begin ui_in_drv[3] <= 1'b1; sched_kind <= 4'd0; end
          end
          4'd3: begin
            if (sched_age == 25) uio_in <= 8'hFE;
            else if (sched_age == 70) begin uio_in <= 8'hF6; sched_kind <= 4'd0; end
          end
          4'd5: begin
            if (sched_age == 120) begin
              uio_in <= 8'hEF;
              $display("[S5 AON 2-CYC PULSE] cyc=%0d drive uio_in[4]=0 for 2 cycles only!", cyc);
            end else if (sched_age == 122) begin
              uio_in <= 8'hFF;
              sched_kind <= 4'd0;
            end
          end
          4'd6: begin
            if (sched_age == 40) begin ui_in_drv[3] <= 1'b1; sched_kind <= 4'd0; end
          end
          4'd7: begin
            if (sched_age == 900) begin ui_in_drv[3] <= 1'b1; sched_kind <= 4'd0; end
          end
          4'd8: begin
            if (sched_age == 120) begin
              ui_in_drv[5] <= 1'b1;
              $display("[S7B 1-CYC FAULT WFI] cyc=%0d assert ui_in[5]=1 for 1 cycle!", cyc);
            end else if (sched_age == 121) begin
              ui_in_drv[5] <= 1'b0;
              sched_kind <= 4'd0;
            end
          end
          default: sched_kind <= 4'd0;
        endcase
      end

      if (uart_got) begin
        $display("[UART] cyc=%0d rx=0x%02h (uo_out=0x%02h)", cyc, uart_byte, uo_out);
        case (uart_byte)
          8'hB0: begin
            s1_b0_checked <= 1'b1;
            if (uo_out[5] !== 1'b0) begin
              $display("[FAIL S1] bio9En=0 compat violated!"); errs <= errs + 1;
            end else $display("[PASS S1a] bio9En=0 compat OK");
          end
          8'h01: begin s1_pass <= 1'b1; $display("[PASS S1] BIO-9 dedicated 1-cyc BCLK + bioMask"); end
          8'hC2: begin ui_in_drv <= 8'h8A; uio_in <= 8'hA5; end
          8'hC3: begin uio_in <= 8'hFF; end
          8'h02: begin s2_pass <= 1'b1; $display("[PASS S2] Atomic x21[23:0] read"); end
          8'h03: begin s3_pass <= 1'b1; $display("[PASS S3] EXTI freeze + M8Slim MUL + Zbb + IRQ + W1C"); end
          8'hD1: begin ui_in_drv[3] <= 1'b0; sched_kind <= 4'd1; sched_age <= 0; end
          8'hD2: begin sched_kind <= 4'd2; sched_age <= 0; end
          8'hD3: begin uio_in <= 8'hFF; sched_kind <= 4'd3; sched_age <= 0; end
          8'hD4: begin uio_in <= 8'hFF; end
          8'h04: begin s4_pass <= 1'b1; $display("[PASS S4] Generalized x20 qwait + deadline escape"); end
          8'hE5: begin uio_in <= 8'hFF; sched_kind <= 4'd5; sched_age <= 0; end
          8'h05: begin s5_pass <= 1'b1; $display("[PASS S5] 2-cyc AON pulse WFE wake + EXTI_PEND retained"); end
          8'hE6: begin ui_in_drv[3] <= 1'b0; sched_kind <= 4'd6; sched_age <= 0; end
          8'hE7: begin ui_in_drv[3] <= 1'b0; sched_kind <= 4'd7; sched_age <= 0; end
          8'hE8: begin ui_in_drv[3] <= 1'b0; sched_kind <= 4'd6; sched_age <= 0; end
          8'h06: begin s6_pass <= 1'b1; $display("[PASS S6] qwaitClr across I$ miss, icFreeze=1, & 0x77E straddle"); end
          8'hE9: begin uio_in <= 8'hDF; end
          8'hEA: begin uio_in <= 8'hFF; end
          8'hEB: begin ui_in_drv[5] <= 1'b0; sched_kind <= 4'd8; sched_age <= 0; end
          8'h07: begin s7_pass <= 1'b1; $display("[PASS S7] W1C simultaneous capture + 1-cyc fault WFI"); end
          8'hAA: begin all_done <= 1'b1; end
          default: begin
            if ((uart_byte & 8'hF0) == 8'hF0) begin
              $display("[FAIL FW] Firmware reported failure code 0x%02h @ cyc=%0d!", uart_byte, cyc);
              errs <= errs + 1; all_done <= 1'b1;
            end
          end
        endcase
      end
    end
  end

  reg [8*512-1:0] hex_path;
  integer i;
  initial begin
    for (i = 0; i < 4096; i = i + 1) flash_mem[i] = 8'h00;
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("[ERROR] Missing +HEX_FILE=..."); $finish;
    end
    $readmemh(hex_path, flash_mem);

    rst_n = 1'b0; ui_in_drv = 8'h92; uio_in = 8'hFF;
    repeat (10) @(posedge clk);
    rst_n = 1'b1;

    while (!all_done && cyc < 150000) @(posedge clk);
    repeat (20) @(posedge clk);

    if (all_done && s1_b0_checked && s1_pass && s2_pass && s3_pass && s4_pass && s5_pass &&
        s6_pass && s7_pass && errs == 0) begin
      $display("======================================================================");
      $display("PASS5C_BIOPIO_EXTI_ALL_SCENARIOS_PASSED (7/7 scenarios, cyc=%0d, errs=0)", cyc);
      $display("======================================================================");
    end else begin
      $display("======================================================================");
      $display("PASS5C_BIOPIO_EXTI_FAILED (cyc=%0d, errs=%0d, flags=%b%b%b%b%b%b%b%b%b)",
               cyc, errs, all_done, s1_b0_checked, s1_pass, s2_pass, s3_pass, s4_pass, s5_pass, s6_pass, s7_pass);
      $display("======================================================================");
      $fatal(1, "BIOPIO EXTI verification failed");
    end
    $finish;
  end
endmodule
