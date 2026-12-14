`timescale 1ns/1ps
// =============================================================================
// Reusable Behavioral W25Q128JV SPI/QSPI Flash Model (0x03 1-bit + 0xEB Quad)
// Supports bootPort 00 (Stock QSPI), bootPort 01 (Split Quad), and bootPort 10 (1-bit SPI).
// Includes optional T_V_NS output delay for realistic GLS / TT-mux simulation.
// =============================================================================
module qspi_flash_model #(
  parameter integer FLASH_BYTES = 16384,
  parameter integer ADDR_MASK   = 16383,
  parameter real    T_V_NS      = 0.0
) (
  input  wire       rst_n,
  input  wire       cs_n,
  input  wire       sck,
  input  wire [3:0] sd_in,      // master -> flash (sd_in[0] = MOSI/SI)
  input  wire [3:0] sd_in_oe,
  output reg  [3:0] sd_out,     // flash -> master (sd_out[1] = MISO/SO in 1-bit mode)
  output reg        sd_out_oe
);
  reg [7:0] mem [0:FLASH_BYTES-1];
  integer   cnt;
  reg [7:0] cmd;
  reg [23:0] addr;
  integer   err_illegal_cmd;
  integer   err_r1_mode;
  integer   txns_03, txns_eb;

  integer init_i;
  initial begin
    for (init_i = 0; init_i < FLASH_BYTES; init_i = init_i + 1) mem[init_i] = 8'h00;
    sd_out          = 4'h0;
    sd_out_oe       = 1'b0;
    cnt             = 0;
    cmd             = 8'h00;
    addr            = 24'h0;
    err_illegal_cmd = 0;
    err_r1_mode     = 0;
    txns_03         = 0;
    txns_eb         = 0;
  end

  always @(posedge cs_n or negedge rst_n) begin
    if (!rst_n || cs_n) begin
      cnt       <= 0;
      cmd       <= 8'h00;
      sd_out_oe <= 1'b0;
      sd_out    <= 4'h0;
    end
  end

  always @(posedge sck) if (rst_n && !cs_n) begin
    if (cnt < 8) begin
      cmd <= {cmd[6:0], sd_in[0]};
      if (cnt == 7) begin
        if ({cmd[6:0], sd_in[0]} == 8'h03)      txns_03 <= txns_03 + 1;
        else if ({cmd[6:0], sd_in[0]} == 8'hEB) txns_eb <= txns_eb + 1;
        else                                    err_illegal_cmd <= err_illegal_cmd + 1;
      end
      cnt <= cnt + 1;
    end else if (cmd == 8'h03) begin
      if (cnt < 32) addr <= {addr[22:0], sd_in[0]};
      cnt <= cnt + 1;
    end else if (cmd == 8'hEB) begin
      if (cnt < 14) addr <= {addr[19:0], sd_in};
      else if (cnt == 14 || cnt == 15) begin
        if (sd_in !== 4'hF || sd_in_oe !== 4'hF) err_r1_mode <= err_r1_mode + 1;
      end
      cnt <= cnt + 1;
    end
  end

  always @(negedge sck) if (rst_n && !cs_n) begin : drv_out
    reg [7:0]  b;
    reg [3:0]  nxt_out;
    integer    bi;
    if (cmd == 8'h03 && cnt >= 32) begin
      bi      = (cnt - 32) % 8;
      b       = mem[(addr + (cnt - 32) / 8) & ADDR_MASK];
      nxt_out = {2'b00, b[7 - bi], 1'b0};
      if (T_V_NS > 0.0) begin
        sd_out_oe <= #(T_V_NS) 1'b1;
        sd_out    <= #(T_V_NS) nxt_out;
      end else begin
        sd_out_oe <= 1'b1;
        sd_out    <= nxt_out;
      end
    end else if (cmd == 8'hEB && cnt >= 20) begin
      b       = mem[(addr + (cnt - 20) / 2) & ADDR_MASK];
      nxt_out = ((cnt - 20) & 1) ? b[3:0] : b[7:4];
      if (T_V_NS > 0.0) begin
        sd_out_oe <= #(T_V_NS) 1'b1;
        sd_out    <= #(T_V_NS) nxt_out;
      end else begin
        sd_out_oe <= 1'b1;
        sd_out    <= nxt_out;
      end
    end else begin
      sd_out_oe <= 1'b0;
      sd_out    <= 4'h0;
    end
  end
endmodule
