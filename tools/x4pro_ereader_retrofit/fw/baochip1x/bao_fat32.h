/*
 * bao_fat32.h — Corruption-Proof Bare-Metal FAT32 & USB-MSC Mutual Exclusion (Baochip-1x)
 *
 * Freestanding C (-Wall -Wextra -Werror, zero malloc):
 *   - MBR partition (type 0x0B / 0x0C) OR Superfloppy FAT32 BPB parser with strict
 *     power-of-2 cluster size & 32-bit overflow guards
 *   - Strictly bounded cluster-chain walker (steps <= vol->max_clusters) that rejects
 *     cyclic/malicious FAT tables with BAO_ERR_CORRUPT in bounded time (ZERO infinite loops!)
 *   - Root & subdirectory 8.3 + VFAT Long File Name (LFN) case-insensitive path lookup
 *   - Multi-sector contiguous burst reads (leverages SPIM1 CMD18 + BIO Core 3 700 MHz DMA)
 *   - File creation/overwrite for Wi-Fi book sync + single-sector atomic CRC-32 bookmark I/O
 *   - Strict FAT32 <-> Corigine USB 2.0 HS MSC mutual-exclusion lock
 */

#ifndef BAO_FAT32_H
#define BAO_FAT32_H

#include "bao_x4p_board.h"
#include "bao_sd_spi_bio_dma.h"
#include "bao_usb_msc_udc.h"

#ifdef __cplusplus
extern "C" {
#endif

#define BAO_FAT32_SECTOR_SIZE      512u
#define BAO_FAT32_EOC              0x0FFFFFFFu
#define BAO_FAT32_EOC_MIN          0x0FFFFFF8u
#define BAO_FAT32_BAD_CLUSTER      0x0FFFFFF7u
#define BAO_FAT32_ATTR_READ_ONLY   0x01u
#define BAO_FAT32_ATTR_HIDDEN      0x02u
#define BAO_FAT32_ATTR_SYSTEM      0x04u
#define BAO_FAT32_ATTR_VOLUME_ID   0x08u
#define BAO_FAT32_ATTR_DIRECTORY   0x10u
#define BAO_FAT32_ATTR_ARCHIVE     0x20u
#define BAO_FAT32_ATTR_LFN         0x0Fu

/* R1-M13: Hard per-walk latency caps (< 64 ms even on 2M-cluster scattered cyclic FAT32!) */
#define BAO_FAT32_MAX_DIR_CLUSTERS  256u
#define BAO_FAT32_MAX_FILE_CLUSTERS 4096u

#define BAO_FAT32_BOOKMARK_MAGIC   0x424B4D31u /* 'BKM1' */
#define BAO_FAT32_BOOKMARK_VERSION 0x00010000u
#define BAO_FAT32_BOOKMARK_PATH    "/BOOKMARK.BIN"

typedef struct {
    bao_blkdev_t *blkdev;
    bool          mounted;
    bool          usb_msc_attached; /* Forbids all FAT32 I/O while true! */
    bool          auto_remount_after_idle; /* R1-M15: Automatic remount on next read after LIGHT_IDLE */
    uint32_t      vbr_lba;
    uint32_t      total_sectors;
    uint32_t      fat_start_lba;
    uint32_t      fat_sz_secs;
    uint8_t       num_fats;
    uint8_t       sec_per_clus;
    uint32_t      bytes_per_clus;
    uint32_t      data_start_lba;
    uint32_t      root_cluster;
    uint32_t      max_clusters;
    uint32_t      max_cluster_id;
    uint32_t      cached_fat_sec_idx;
    bool          fat_cache_dirty;
    uint8_t       fat_cache[BAO_FAT32_SECTOR_SIZE];
    uint32_t      bookmark_lba;
} bao_fat32_vol_t;

typedef struct {
    bao_fat32_vol_t *vol;
    uint32_t         first_cluster;
    uint32_t         file_size;
    uint32_t         dir_lba;
    uint16_t         dir_offset;
    uint8_t          attr;
    uint32_t         cur_cluster;
    uint32_t         cur_cluster_idx;
} bao_fat32_file_t;

typedef struct {
    uint32_t magic;            /* BAO_FAT32_BOOKMARK_MAGIC ('BKM1') */
    uint32_t version;          /* BAO_FAT32_BOOKMARK_VERSION */
    char     book_path[64];    /* Null-terminated e-book path */
    uint32_t byte_offset;      /* Current reading byte offset */
    uint32_t page_index;       /* Current page number */
    uint32_t total_pages;      /* Total pages in book */
    uint8_t  orientation;      /* bao_epd_rot_t (0..3) */
    uint8_t  frontlight_pct;   /* 0..100% */
    uint8_t  warm_pct;         /* 0..100% */
    uint8_t  reserved0;
    uint16_t fast_streak_count;/* EPD anti-ghosting fast streak counter */
    uint16_t pages_since_full; /* EPD full-refresh cadence counter */
    uint32_t rtc_epoch;        /* Internal 32.768 kHz AO-RTC timestamp */
    uint32_t crc32;            /* IEEE 802.3 CRC-32 over preceding bytes */
} bao_fat32_bookmark_t;

_Static_assert(sizeof(bao_fat32_bookmark_t) <= BAO_FAT32_SECTOR_SIZE,
               "bao_fat32_bookmark_t must fit inside a single atomic 512-byte sector");

/* --- Volume Mount, Flush & Bounded Cluster-Chain Operations --- */
int  bao_fat32_mount(bao_fat32_vol_t *vol, bao_blkdev_t *blkdev);
int  bao_fat32_unmount(bao_fat32_vol_t *vol);
int  bao_fat32_flush(bao_fat32_vol_t *vol);
int  bao_fat32_next_cluster(bao_fat32_vol_t *vol, uint32_t cluster,
                            uint32_t *out_next, bool *out_is_eoc);
int  bao_fat32_validate_chain(bao_fat32_vol_t *vol, uint32_t first_cluster,
                              uint32_t *out_chain_len);

/* --- File Lookup (8.3 + VFAT LFN), Arbitrary Byte-Offset Read & File Write --- */
int  bao_fat32_open_path(bao_fat32_vol_t *vol, const char *path, bao_fat32_file_t *out_file);
int  bao_fat32_read(bao_fat32_file_t *file, uint32_t offset, uint8_t *dst,
                    uint32_t len, uint32_t *out_bytes_read);
int  bao_fat32_write_file(bao_fat32_vol_t *vol, const char *path,
                          const uint8_t *data, uint32_t len);

/* --- Atomic Single-Sector Bookmark / Reading-State Persistence (Magic + CRC-32) --- */
int  bao_fat32_save_bookmark(bao_fat32_vol_t *vol, const bao_fat32_bookmark_t *bm);
int  bao_fat32_load_bookmark(bao_fat32_vol_t *vol, bao_fat32_bookmark_t *out_bm);

/* --- Strict FAT32 <-> Corigine USB 2.0 HS MSC Mutual-Exclusion Lock --- */
int  bao_storage_enter_usb_msc(bao_fat32_vol_t *vol, bao_usb_msc_ctx_t *usb,
                               bao_blkdev_t *blkdev);
int  bao_storage_exit_usb_msc(bao_fat32_vol_t *vol, bao_usb_msc_ctx_t *usb);
bool bao_storage_is_usb_msc_attached(const bao_fat32_vol_t *vol);

#ifdef __cplusplus
}
#endif

#endif /* BAO_FAT32_H */
