// =============================================================================
// Track 17 Deliverable 1: Real-Time 4-Voice Polyphonic MIDI Chiptune Synth
// Target: Locked 1,264-FF TV0Bio-Harvard (Pass-5D), 48.0 MHz, bootPort = 2'b00
//
// Pinout (bootPort = 2'b00, Stock TT QSPI PMOD on uio[5:0], ui_in[5:0] = 6'b0):
//   uio[6]    = MIDI RX (31.250 kbps 8N1 via Pass-5D B uio[6] + D1 edgeSrcUio=1)
//   uo_out[0] = Active chord synthesis hot-loop ROI (TB checks hot_flash_txns==0)
//   uo_out[1] = Post-Note-Off release/silence ROI   (TB checks hot_flash_txns==0)
//   uo_out[2] = MIDI RX burst hot-loop ROI          (TB checks hot_flash_txns==0)
//   uo_out[4] = HW UART TX (8N1, baudDiv=8 -> sync markers + crt0 0xAA on PASS)
//   uo_out[7] = HW DAC_PWM (DAC_MODE_PWM1 /1 @ 46.875 kHz, 9.84 ENOB live audio)
//
// Real-Time Architecture (.text.hot <= 512 B, dtcm_static <= 512 B, ZERO PSRAM):
//   - midi_rx_burst_hot (.text.hot): Self-warming Pass-5D D1 edge-triggered 8N1
//     MIDI RX on uio[6] (QWAIT_UI_EDGE w/ edgeSrcUio=1) with inter-byte idle
//     timeout escape -> 0 Flash misses across arbitrary MIDI / running-status bursts.
//   - synth_render_hot (.text.hot): Self-warming 4-voice polyphonic mixer locked
//     to exact 1,024-cycle (46.875 kHz) PWM periods via 4x QWAIT_ALIGN256:
//       * Voice 0: 25% duty Pulse wave (Zba sh1add + Zicond, zero DC)
//       * Voice 1: 50% duty Pulse wave (Zicond, zero DC)
//       * Voice 2: Triangle wave (branchless Zicond/XOR fold + hardware MUL gain)
//       * Voice 3: 15-bit maximal-length LFSR Noise Percussion (exp decay env)
//     Writes DAC_PWM_CFG strictly in the guaranteed-LOW tail ([968..1012] mod
//     1024) with output clamped to [64..960] -> 0 PWM glitches, 0 Flash misses!
// =============================================================================
#include "tv0bio.h"

#ifndef MIDI_BAUD_DIV
#define MIDI_BAUD_DIV 1536u       // Exact 48.0 MHz / 31,250 bps MIDI 1.0 default
#endif

#ifndef SYNTH_OCTAVE_SHIFT
#define SYNTH_OCTAVE_SHIFT 0u     // 0 = concert pitch (C4..G4); 2 = C6..G6 fast DFT
#endif

#define CHORD_PWM_FRAMES   256u   // 256 * 1024 cyc = 5.461 ms @ 46.875 kHz
#define SILENCE_PWM_FRAMES 48u    // Smooth Note-Off release + >=24 exact 512 DC frames

// 12-tone equal-temperament phase increments at Fs = 48,000,000 / 1024 = 46,875 Hz
// for C4 (MIDI 60 = 261.6256 Hz) .. B4 (MIDI 71 = 493.8833 Hz).
// Lives in .rodata (Flash), read ONLY by cold MIDI parser (0 B D-TCM cost!).
static const uint32_t NOTE_INC_C4[12] = {
  23972535u, // C4  261.626 Hz
  25397987u, // C#4 277.183 Hz
  26908203u, // D4  293.665 Hz
  28508218u, // D#4 311.127 Hz
  30203502u, // E4  329.628 Hz
  31999502u, // F4  349.228 Hz
  33902267u, // F#4 369.994 Hz
  35918226u, // G4  391.995 Hz
  38054007u, // G#4 415.305 Hz
  40316768u, // A4  440.000 Hz
  42714098u, // A#4 466.164 Hz
  45254020u, // B4  493.883 Hz
};

typedef struct {
  uint32_t ph[3];      // 32-bit phase accumulators for tonal Voices 0..2
  uint32_t inc[3];     // 32-bit phase increments for tonal Voices 0..2
  uint8_t  note[3];    // Assigned MIDI note numbers for Voices 0..2
  uint8_t  gate[3];    // Gate state (1 = held, 0 = releasing)
  uint8_t  env[3];     // Current amplitude scale: v0 unit (40), v1 (64), v2 (96)
  uint8_t  n_env;      // Voice 3 LFSR noise percussion envelope (0..144)
  uint16_t lfsr;       // Voice 3 15-bit maximal-length LFSR (x^15 + x^14 + 1)
  uint8_t  running_st; // MIDI 1.0 Running Status byte
  uint8_t  status_msgs;// Count of status-initiated MIDI messages received
  uint8_t  voices_hit; // Bitmask of voices triggered (bits 0..3 -> 0x0F = 4 voices)
  uint8_t  pad;
} synth_state_t;

static synth_state_t g_synth;
static synth_state_t g_warm_synth;
static uint8_t       g_midi_buf[16];

// -----------------------------------------------------------------------------
// Disjoint-Phase Self-Warming Kernel (.text, aligned(128), <= 384 B):
// 8N1 MIDI RX burst on uio[6] (Pass-5D B + D1 edgeSrcUio=1, ZERO ui_in jumpers!)
// Self-warms EVERY I-Cache line on pass=0 (with bioMask=0 -> 0 pin glitches)
// so pass=1 runs 100% resident with 0 Flash misses (hot_flash_txns == 0).
// Returns number of bytes received (or negative on framing error).
// -----------------------------------------------------------------------------
__attribute__((noinline, aligned(128)))
static int midi_rx_burst_hot(uint8_t *dst, uint32_t max_bytes, uint32_t baud_div,
                             uint8_t sync_marker) {
  int count = 0;
  uint32_t half_div = baud_div >> 1;
  uint32_t qtr_div  = baud_div >> 2;
  uint32_t first_to = baud_div * 48u;
  uint32_t idle_to  = baud_div * 4u;

  for (uint32_t pass = 0u; pass < 2u; pass++) {
    uint32_t live = pass;
    uint32_t lim  = live ? max_bytes : 1u;
    count = 0;

    while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
    bio_set_mask(live ? 0xFFu : 0x00u);
    bio_write(0x04u);          // uo_out[2] = 1 on live pass (0 glitches on warm-up!)
    if (live) uart_tx_byte(sync_marker);

    for (uint32_t i = 0u; i < lim; i++) {
      uint32_t to = (i == 0u) ? first_to : idle_to;
      wfe_arm_pin_wait_timeout(0x40u, live ? to : 32u);

      if (live) bio_qwait(QWAIT_UI_EDGE);
      uint32_t t_start = bio_cycle();
      if (live && ((WFE_CFG & 0x02u) != 0u)) {
        break;                 // Clean inter-burst idle timeout escape!
      }

      uint32_t bc = live ? baud_div : 0u;
      uint32_t sample_t = t_start + (live ? (baud_div + half_div) : 0u);
      uint32_t val = 0u;
      for (uint32_t b = 0u; b < 8u; b++) {
        while ((int32_t)(bio_cycle() - sample_t) < 0) {}
        uint32_t bit = (bio_read_in() >> 6) & 1u;
        val |= (bit << b);
        sample_t += bc;
      }

      uint32_t stop_t = sample_t - (live ? qtr_div : 0u);
      while ((int32_t)(bio_cycle() - stop_t) < 0) {}
      uint32_t stop_hi = (bio_read_in() >> 6) & 1u;
      if (live && stop_hi == 0u) {
        count = -1;            // Framing error (stop bit LOW)
        break;
      }
      dst[i] = (uint8_t)val;
      count++;
    }

    bio_write(0x00u);
    bio_set_mask(0xFFu);
  }
  return count;
}

// -----------------------------------------------------------------------------
// Hot Kernel (.text.hot, aligned(128), <= 512 B): Self-warming 4-Voice Polyphonic
// Chiptune Mixer lock-stepped to EXACT 1,024-cycle (46.875 kHz) DAC_MODE_PWM1
// periods via 4x QWAIT_ALIGN256! Warm-up pass=0 walks EVERY instruction and
// cache line using g_warm_synth & bioMask=0 -> guaranteed 0 Flash misses on pass=1!
// -----------------------------------------------------------------------------
__attribute__((section(".text.hot"), noinline, aligned(128)))
static uint32_t synth_render_hot(synth_state_t *st, uint32_t n_frames, uint32_t roi_mask) {
  uint32_t last_lvl = 512u;

  for (uint32_t pass = 0u; pass < 2u; pass++) {
    uint32_t live  = pass;
    uint32_t total = live ? (n_frames + 1u) : 1u;
    synth_state_t *cur = live ? st : &g_warm_synth;

    while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
    DAC_PWM_CFG = 0u;
    // Align cleanly to [780..950] mod 1024 so initial QWAIT_ALIGN256 lands at 0 mod 1024
    while (((bio_cycle() & 0x3FFu) < 780u) || ((bio_cycle() & 0x3FFu) > 950u)) {}
    bio_set_mask(live ? 0xFFu : 0x00u);
    bio_write(roi_mask);
    bio_qwait(QWAIT_ALIGN256);

    for (uint32_t k = 0u; k < total; k++) {
      // Advance 32-bit phase accumulators for Voices 0..2
      for (uint32_t v = 0u; v < 3u; v++) {
        cur->ph[v] += cur->inc[v];
      }

      // Voice 0: 25% duty Pulse wave (+3*e0 for phase<0.25, -e0 for >=0.25 -> 0 DC!)
      uint32_t q0 = cur->ph[0] >> 30;
      uint32_t e0 = cur->env[0];
      int32_t mix = 512 + (int32_t)rv_czero_nez(rv_sh1add(e0, e0), q0)
                        - (int32_t)rv_czero_eqz(e0, q0);

      // Voice 1: 50% duty Pulse wave (+e1 / -e1 -> 0 DC!)
      uint32_t h1 = cur->ph[1] >> 31;
      uint32_t e1 = cur->env[1];
      mix += (int32_t)rv_czero_nez(e1, h1) - (int32_t)rv_czero_eqz(e1, h1);

      // Voice 2: Triangle wave via branchless Zicond/XOR fold + hardware MUL gain
      uint32_t p2   = cur->ph[2];
      uint32_t fold = ((p2 >> 23) & 0xFFu) ^ rv_czero_eqz(0xFFu, p2 >> 31);
      mix += (((int32_t)fold - 128) * (int32_t)cur->env[2]) >> 7;

      // Voice 3: 15-bit LFSR noise percussion (x^15 + x^14 + 1) + branchless exp decay
      uint32_t lf = cur->lfsr;
      lf = (lf >> 1) | (((lf ^ (lf >> 1)) & 1u) << 14);
      cur->lfsr = (uint16_t)lf;
      uint32_t ne = cur->n_env;
      mix += (int32_t)rv_czero_eqz(ne, lf & 1u) - (int32_t)rv_czero_nez(ne, lf & 1u);
      cur->n_env = (uint8_t)(ne - rv_czero_nez((ne + 7u) >> 3, (k & 3u) ^ 3u));

      // Branchless release decay when Note-Off clears gate[0..2]
      for (uint32_t v = 0u; v < 3u; v++) {
        uint32_t ev = cur->env[v];
        cur->env[v] = (uint8_t)(ev - rv_czero_nez((ev + 3u) >> 2, cur->gate[v]));
      }

      // Zbb clamp strictly into [64..960] (glitch-free DAC update headroom!)
      uint32_t lvl = (uint32_t)rv_max(64, rv_min(960, mix));
      last_lvl = lvl;

      // 3x QWAIT_ALIGN256 -> advance past 256, 512, 768 mod 1024
      for (uint32_t q = 0u; q < 3u; q++) bio_qwait(QWAIT_ALIGN256);
      // Wait into guaranteed-LOW PWM tail [968..1012] before updating DAC_PWM_CFG
      while ((bio_cycle() & 0x3FFu) < 968u) {}
      DAC_PWM_CFG = rv_czero_eqz(DAC_PWM_MAKE(1u, DAC_MODE_PWM1, lvl), live);
      // 4th QWAIT_ALIGN256 -> lock-step to exact 1,024-cycle PWM frame boundary!
      bio_qwait(QWAIT_ALIGN256);
    }

    delay_cycles(16u);
    bio_write(0x00u);
    bio_set_mask(0xFFu);
  }
  return last_lvl;
}

// -----------------------------------------------------------------------------
// Cold MIDI 1.0 Note-to-Phase-Increment & Running-Status Message Dispatcher
// -----------------------------------------------------------------------------
static uint32_t midi_note_to_inc(uint8_t note) {
  int32_t semi = (int32_t)note + (int32_t)(SYNTH_OCTAVE_SHIFT * 12u) - 60;
  int32_t oct  = 0;
  while (semi < 0)   { semi += 12; oct--; }
  while (semi >= 12) { semi -= 12; oct++; }
  uint32_t base = NOTE_INC_C4[semi];
  if (oct >= 0) return base << (uint32_t)oct;
  return base >> (uint32_t)(-oct);
}

static void midi_apply_msg(synth_state_t *st, uint8_t status, uint8_t d1, uint8_t d2) {
  uint8_t cmd = status & 0xF0u;
  uint8_t ch  = status & 0x0Fu;

  if (cmd == 0x90u && d2 != 0u) {
    if (ch == 9u) {
      // MIDI Channel 10 (0-based 9): Trigger Voice 3 LFSR Noise Percussion!
      st->lfsr  = 0x4001u;
      st->n_env = (uint8_t)rv_min(144, (int32_t)(d2 + (d2 >> 1)));
      st->voices_hit |= 0x08u;
    } else {
      // Allocate first inactive tonal voice (0=25% Pulse, 1=50% Pulse, 2=Triangle)
      uint32_t v = 0u;
      while (v < 3u && st->gate[v] != 0u) v++;
      if (v >= 3u) v = 2u;
      st->note[v] = d1;
      st->inc[v]  = midi_note_to_inc(d1);
      st->ph[v]   = 0u;
      st->gate[v] = 1u;
      st->env[v]  = (v == 0u) ? 40u : ((v == 1u) ? 64u : 96u);
      st->voices_hit |= (uint8_t)(1u << v);
    }
  } else if (cmd == 0x80u || (cmd == 0x90u && d2 == 0u)) {
    // Note-Off: release matching voice(s) cleanly to silence
    for (uint32_t v = 0u; v < 3u; v++) {
      if (st->note[v] == d1) st->gate[v] = 0u;
    }
  }
}

static uint32_t midi_parse_burst(synth_state_t *st, const uint8_t *buf, uint32_t len) {
  uint32_t events = 0u;
  uint32_t pos = 0u;

  while (pos < len) {
    uint8_t b = buf[pos];
    if (b >= 0xF8u) {
      pos++;                   // Ignore MIDI System Real-Time single-byte messages
      continue;
    }
    if ((b & 0x80u) != 0u) {
      st->running_st = b;
      st->status_msgs++;
      pos++;
    }
    uint8_t st_b = st->running_st;
    uint8_t cmd  = st_b & 0xF0u;
    if (cmd == 0x80u || cmd == 0x90u || cmd == 0xA0u || cmd == 0xB0u || cmd == 0xE0u) {
      if (pos + 1u >= len) break;
      midi_apply_msg(st, st_b, buf[pos], buf[pos + 1u]);
      pos += 2u;
      events++;
    } else if (cmd == 0xC0u || cmd == 0xD0u) {
      if (pos >= len) break;
      pos += 1u;
    } else {
      pos++;
    }
  }
  return events;
}

int main(void) {
  // Enforce bootPort == 2'b00 (Stock TT QSPI PMOD on uio[5:0])
  if (tv_boot_port() != 0u) return 1;

  // Pass-5D B + D1 pinmux:
  //   uoFunc=1 (HW UART TX on uo_out[4], BIO on uo_out[3:0])
  //   uioBioEn=0x40 (unlock uio[6] for MIDI RX; uio[5:0] T4-locked to QSPI Flash!)
  //   bioInSrc=1 (x21[7:0] reads uioSync2), dacPwmEn=1 (uo_out[7]=DAC_PWM1),
  //   edgeSrcUio=1 (Pass-5D D1: QWAIT_UI_EDGE monitors uio_in[6] directly — 0 jumpers!)
  IO_CFG = io_cfg_make_p5d(1u, 0x40u, 1u, 0u, 1u, 0u, 0u, 0u, 1u, 0u);
  DAC_PWM_CFG = 0u;
  bio_set_dir(0x00u);          // uio[6] = input (MIDI RX)
  bio_set_mask(0xFFu);
  bio_write(0x00u);
  delay_cycles(8u);            // Settle WfePatAon uiPrev after edgeSrcUio 0->1 switch

  tv_memset(&g_synth, 0u, sizeof(g_synth));
  g_synth.lfsr = 0x4001u;

  uint32_t qcfg = qspi_enter_realtime();

  // =========================================================================
  // PHASE 1: Receive 4 MIDI Note-On Messages on uio[6] -> Synthesize 256 Frames
  //   0x90 0x3C 0x7F (C -> Voice 0 25% Pulse)
  //   0x90 0x40 0x7F (E -> Voice 1 50% Pulse)
  //   0x90 0x43 0x7F (G -> Voice 2 Triangle)
  //   0x99 0x24 0x60 (Ch10 Drum -> Voice 3 15-bit LFSR Noise w/ exp decay)
  // =========================================================================
  int n1 = midi_rx_burst_hot(g_midi_buf, 16u, MIDI_BAUD_DIV, 0x11u);
  if (n1 < 12) return 2;
  uint32_t ev1 = midi_parse_burst(&g_synth, g_midi_buf, (uint32_t)n1);
  if (ev1 != 4u || g_synth.voices_hit != 0x0Fu) return 3;

  // Synthesize 256 consecutive 1024-cycle (46.875 kHz) live 4-voice chord frames!
  (void)synth_render_hot(&g_synth, CHORD_PWM_FRAMES, 0x01u);

  // =========================================================================
  // PHASE 2: Receive Running-Status MIDI Note-Off (0x80 3C 00 40 00 43 00)
  //          -> Verify Smooth Exponential Decay to Mid-Rail DC Silence (512)
  // =========================================================================
  int n2 = midi_rx_burst_hot(g_midi_buf, 16u, MIDI_BAUD_DIV, 0x12u);
  if (n2 < 7) return 4;
  uint32_t ev2 = midi_parse_burst(&g_synth, g_midi_buf, (uint32_t)n2);
  if (ev2 != 3u) return 5;
  if ((g_synth.gate[0] | g_synth.gate[1] | g_synth.gate[2]) != 0u) return 6;

  uint32_t final_lvl = synth_render_hot(&g_synth, SILENCE_PWM_FRAMES, 0x02u);
  DAC_PWM_CFG = 0u;
  if (final_lvl != 512u) return 7;

  qspi_exit_realtime(qcfg);

  // Emit telemetry bytes on HW UART TX before crt0 emits final 0xAA PASS byte
  uart_tx_byte(0x51u);                       // Track 17 MIDI Synth marker
  uart_tx_byte(g_synth.status_msgs);         // 5 status-initiated MIDI messages
  uart_tx_byte((uint8_t)rv_cpop((uint32_t)g_synth.voices_hit)); // 4 active voices
  return 0;
}
