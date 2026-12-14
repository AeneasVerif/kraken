`timescale 1ns/1ps
// =============================================================================
// Hardware UART TX Monitor (samples uo_out[4] at 8N1, baudDiv=8 cycles/bit)
// Arms only after observing idle HIGH (eliminating boot uoFunc=0->1 glitches)
// and enforces valid stop-bit HIGH. Works identically on RTL and Post-GRT GLS!
// =============================================================================
module uart_rx_mon #(
  parameter integer BAUD_DIV = 8
) (
  input  wire       clk,
  input  wire       rst_n,
  input  wire       tx_pin,
  output reg        rx_valid,
  output reg  [7:0] rx_byte
);
  reg       seen_idle;
  reg       busy;
  integer   cnt, bit_idx;
  reg [7:0] sh;
  reg       prev_pin;

  initial begin
    seen_idle = 1'b0;
    busy      = 1'b0;
    cnt       = 0;
    bit_idx   = 0;
    sh        = 8'h00;
    prev_pin  = 1'b0;
    rx_valid  = 1'b0;
    rx_byte   = 8'h00;
  end

  always @(posedge clk) begin
    rx_valid <= 1'b0;
    if (!rst_n) begin
      seen_idle <= 1'b0;
      busy      <= 1'b0;
      prev_pin  <= 1'b0;
    end else begin
      if (!seen_idle) begin
        if (tx_pin === 1'b1) seen_idle <= 1'b1;
      end else if (!busy) begin
        if (prev_pin === 1'b1 && tx_pin === 1'b0) begin
          busy    <= 1'b1;
          cnt     <= BAUD_DIV / 2;
          bit_idx <= 0;
        end
      end else begin
        if (cnt == 0) begin
          if (bit_idx == 0) begin
            if (tx_pin !== 1'b0) busy <= 1'b0;
            else begin bit_idx <= 1; cnt <= BAUD_DIV - 1; end
          end else if (bit_idx <= 8) begin
            sh[bit_idx - 1] <= tx_pin;
            bit_idx         <= bit_idx + 1;
            cnt             <= BAUD_DIV - 1;
          end else begin
            busy <= 1'b0;
            if (tx_pin === 1'b1) begin
              rx_valid <= 1'b1;
              rx_byte  <= sh;
            end
          end
        end else begin
          cnt <= cnt - 1;
        end
      end
      prev_pin <= tx_pin;
    end
  end
endmodule
