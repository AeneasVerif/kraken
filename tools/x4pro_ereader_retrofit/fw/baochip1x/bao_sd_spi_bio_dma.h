/*
 * bao_sd_spi_bio_dma.h — Baochip-1x microSD SPI (SPIM1) & BIO Core 3 Mem2Mem DMA
 *
 * - Explicitly bypasses Baochip-1x's 3 broken SDIO RTL bugs via SPIM1 (PC7/8/11/12)
 * - Rev K K5 PC9 (SD_PWR_EN, active-HIGH TPS22919DCKR + 1.0k PD) 4-attempt mount retry with
 *   OEM 80ms LOW (OFF/QOD) -> 120ms HIGH (ON) pulse + CMD0/CMD8/ACMD41/CMD58/CMD17 sector-0
 *   verification + pad-float shutdown() (GPIOPU=0, PC9=0 -> 0.00 uA pull-up leak!)
 * - BIO Core 3 (mach_3, 700 MHz PicoRV32) mem2mem DMA replacing unusable PL230 MDMA,
 *   using hardware BDMA filter windows + VexRiscv .word 0x500F D-cache flush.
 */

#ifndef BAO_SD_SPI_BIO_DMA_H
#define BAO_SD_SPI_BIO_DMA_H

#include "bao_x4p_board.h"

#ifdef __cplusplus
extern "C" {
#endif

#define BAO_SD_SECTOR_SIZE        512u
#define BAO_SD_INIT_SPI_HZ        400000u
#define BAO_SD_DATA_SPI_HZ        20000000u /* clkdiv=3 @ 99MHz -> 16.5 MHz <= 20 MHz */
#define BAO_SD_MOUNT_MAX_ATTEMPTS 4u
#define BAO_SD_PWR_OFF_PULSE_MS   80u
#define BAO_SD_PWR_ON_SETTLE_MS   120u
#define BAO_SD_MULTI_CHUNK_SECTORS 8u         /* 4 KiB BIO Core 3 DMA burst chunk */
#define BAO_SD_IFRAM_STAGE0_ADDR  0x50008000u /* 4 KiB IFRAM0 staging window A */
#define BAO_SD_IFRAM_STAGE1_ADDR  0x50009000u /* 4 KiB IFRAM0 staging window B */

typedef struct {
    bool     mounted;
    bool     is_sdhc;
    uint8_t  clkdiv;
    uint8_t  mount_attempts_used;
    uint32_t sector_count;
    uint32_t ocr;
    uint8_t  sector0_sig[2]; /* MBR 0x55 0xAA diagnostic */
    uint32_t cmd18_multi_reads;
    uint32_t cmd12_stops;
    uint32_t cmd25_multi_writes;
    uint32_t acmd23_pre_erases;
    uint32_t bio_dma_4k_chunks;
} bao_sd_ctx_t;

/* Generic 512-byte block device interface consumed by USB MSC */
typedef struct {
    void     *priv;
    uint32_t  sector_count;
    int     (*read_sectors)(void *priv, uint32_t lba, uint32_t count, uint8_t *dst);
    int     (*write_sectors)(void *priv, uint32_t lba, uint32_t count, const uint8_t *src);
    int     (*sync)(void *priv);
    int     (*ensure_ready)(void *priv, uint32_t *out_sector_count);
} bao_blkdev_t;

/* --- microSD 4-Wire SPI Driver (SPIM1, With SD SPI CRC-16-CCITT & CSD v1/v2, R1-L13) --- */
uint16_t bao_sd_crc16_ccitt(const uint8_t *data, size_t len);
bool bao_sd_card_inserted(void);
int  bao_sd_mount(bao_sd_ctx_t *ctx);
int  bao_sd_read_multi_blocks(bao_sd_ctx_t *ctx, uint32_t lba, uint32_t count, uint8_t *dst);
int  bao_sd_write_multi_blocks(bao_sd_ctx_t *ctx, uint32_t lba, uint32_t count, const uint8_t *src);
int  bao_sd_read_sectors(bao_sd_ctx_t *ctx, uint32_t lba, uint32_t count, uint8_t *dst);
int  bao_sd_write_sectors(bao_sd_ctx_t *ctx, uint32_t lba, uint32_t count, const uint8_t *src);
int  bao_sd_sync(bao_sd_ctx_t *ctx);
int  bao_sd_shutdown(bao_sd_ctx_t *ctx);
void bao_sd_fill_blkdev(bao_sd_ctx_t *ctx, bao_blkdev_t *out_dev);

/* --- BIO Core 3 (mach_3, 700 MHz PicoRV32) Mem2Mem DMA --- */
#define BAO_BIO_DMA_CORE_ID       3u
#define BAO_BIO_DMA_EVENT_DONE    (1u << 3)
#define BAO_BIO_DMA_IMEM_WORDS    14u

extern const uint32_t BAO_BIO_CORE3_DMA_IMEM[BAO_BIO_DMA_IMEM_WORDS];

/* Program BDMA anti-tamper filter (BAO_BIO_CONFIG[7]=0, memGutter/periGutter=0x5000_0000, 4 windows) */
int  bao_bio_configure_tamper_filter(void);
/* BIO Erratum E15 workaround: unblock FIFO wait + execute ebreak park sentinel before stopping core */
void bao_bio_park_and_stop_core(uint32_t core_id);

int  bao_bio_dma_init(void);
int  bao_bio_dma_memcpy(uint32_t dst_addr, uint32_t src_addr, uint32_t len_bytes);
int  bao_bio_dma_start(uint32_t dst_addr, uint32_t src_addr, uint32_t len_bytes);
bool bao_bio_dma_busy(void);
int  bao_bio_dma_wait(uint32_t *out_final_dst);

#ifdef __cplusplus
}
#endif

#endif /* BAO_SD_SPI_BIO_DMA_H */
