/*
 * common_cw2017_regs.h — Unified Authentic CellWise CW2017BAAD Fuel Gauge Register Map
 *
 * Closes R1-H08:
 *   Single source-of-truth header shared by BOTH Board 1 (Baochip-1x `bao_i2c_sensors.c`)
 *   AND Board 2 (TTIHP27a `ttink_x4p_reve_prod_fw.c` & `ttink_x4p_reve_fw.c`), plus host
 *   and SystemVerilog independent CW2017 behavioral device models.
 *
 * Verified against upstream Linux kernel `drivers/power/supply/cw2017_battery.c` (Cellwise /
 * Rockchip BSP driver for 80-byte-BATINFO CW2017, distinct from 64-byte CW2015) and XTEink
 * X4 Pro OEM `BatteryMonitor.cpp` (`docs/x4pro_ground_truth.md` §8.1):
 *   - 0x00 : REG_VERSION     (chip ID/running state; running satisfies `(ver & 0xFD) == 0x0D`)
 *   - 0x02 : REG_VCELL_H     (14-bit VCELL upper 6 bits `[5:0]`; 0.3125 mV/LSB = 5/16 mV)
 *   - 0x03 : REG_VCELL_L     (14-bit VCELL lower 8 bits `[7:0]`)
 *   - 0x04 : REG_SOC_INT     (integer State-of-Charge `0..100` %; `0xFF` while initializing)
 *   - 0x05 : REG_SOC_DECIMAL (fractional `1/256` % State-of-Charge)
 *   - 0x06 : REG_TEMP        (die/NTC temperature: `T_C = -40 + reg / 2`)
 *   - 0x08 : REG_MODE_CONFIG (`0xF0` = DEFAULT/SLEEP, `0x30` = RESTART, `0x00` = NORMAL)
 *   - 0x09 : REG_INTERRUPT   (interrupt status / flags)
 *   - 0x0A : REG_INT_CONFIG  (interrupt enable mask: `EN_TMN`[6], `EN_TMX`[5], `EN_SOC`[4])
 *   - 0x0B : REG_SOC_ALERT   (`bit 7 = 0x80` = `CONFIG_UPDATE_FLG` [`UFG`], `[6:0]` = `ATHD`)
 *   - 0x0C : REG_TEMP_MAX    (max temperature alert threshold)
 *   - 0x0D : REG_TEMP_MIN    (min temperature alert threshold)
 *   - 0x0E : REG_VOLT_ID_H   (battery ID ADC high byte)
 *   - 0x0F : REG_VOLT_ID_L   (battery ID ADC low byte)
 *   - 0x10..0x5F : REG_BATINFO (80-byte cell characterization curve block)
 */

#ifndef COMMON_CW2017_REGS_H
#define COMMON_CW2017_REGS_H

#define CW2017_I2C_ADDR7           0x63u
#define CW2017_SIZE_BATINFO        80u
#define CW2017_BATINFO_LEN         CW2017_SIZE_BATINFO

/* Authentic CellWise CW2017 Register Offsets (`drivers/power/supply/cw2017_battery.c`) */
#define CW2017_REG_VERSION         0x00u
#define CW2017_REG_VCELL_H         0x02u
#define CW2017_REG_VCELL_HI        CW2017_REG_VCELL_H
#define CW2017_REG_VCELL_L         0x03u
#define CW2017_REG_VCELL_LO        CW2017_REG_VCELL_L
#define CW2017_REG_SOC_INT         0x04u
#define CW2017_REG_SOC_HI          CW2017_REG_SOC_INT
#define CW2017_REG_SOC_DECIMAL     0x05u
#define CW2017_REG_SOC_LO          CW2017_REG_SOC_DECIMAL
#define CW2017_REG_TEMP            0x06u
#define CW2017_REG_MODE_CONFIG     0x08u
#define CW2017_REG_INTERRUPT       0x09u
#define CW2017_REG_INT_CONFIG      0x0Au
#define CW2017_REG_SOC_ALERT       0x0Bu
#define CW2017_REG_TEMP_MAX        0x0Cu
#define CW2017_REG_TEMP_MIN        0x0Du
#define CW2017_REG_VOLT_ID_H       0x0Eu
#define CW2017_REG_VOLT_ID_L       0x0Fu
#define CW2017_REG_BATINFO         0x10u /* 0x10..0x5F (80 bytes) */
#define CW2017_REG_BATINFO_END     0x5Fu

/* CW2017_REG_MODE_CONFIG (0x08) Operating Modes (`0xF0 -> 0x30 -> 0x00` soft-reset) */
#define CW2017_MODE_NORMAL         0x00u
#define CW2017_MODE_RESTART        0x30u
#define CW2017_MODE_SLEEP_MASK     0xC0u
#define CW2017_MODE_DEFAULT        0xF0u

/* CW2017_REG_INT_CONFIG (0x0A) Interrupt Enable Bits */
#define CW2017_INT_EN_SOC          (1u << 4)
#define CW2017_INT_EN_TEMP_MAX     (1u << 5)
#define CW2017_INT_EN_TEMP_MIN     (1u << 6)

/* CW2017_REG_SOC_ALERT (0x0B) Profile Update Flag (`UFG`) & Alert Threshold (`ATHD`) */
#define CW2017_CONFIG_UPDATE_FLG   0x80u
#define CW2017_SOC_ALERT_UFG       CW2017_CONFIG_UPDATE_FLG
#define CW2017_SOC_ALERT_ATHD_MASK 0x7Fu

/* CW2017_REG_VERSION (0x00) Running-Engine Predicate (`0x0D` or `0x0F`, startup `0xA0`) */
#define CW2017_VERSION_RUNNING(v)  ((((uint32_t)(v)) & 0xFDu) == 0x0Du)

#endif /* COMMON_CW2017_REGS_H */
