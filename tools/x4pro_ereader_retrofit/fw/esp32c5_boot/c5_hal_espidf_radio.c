/*
 * c5_hal_espidf_radio.c — Optional ESP-IDF Wi-Fi 6 (2.4/5 GHz) & BLE 5 HAL Binding Adapter
 *
 * Closes R1-M20 & R2J-M1:
 *   - When compiled inside a full ESP-IDF v5.4+ project (`ESP_IDF_VERSION` defined), binds real
 *     `esp_wifi` / `esp_netif` STA and NimBLE GAP advertising callbacks into `c5_hal_t`.
 *   - When compiled in standalone freestanding mode (`ESP_IDF_VERSION` not defined), leaves all
 *     radio hooks `NULL` and returns `C5_ERR_NO_RADIO` (-19) so `CONNECT_AP`, `FETCH_BOOK_CHUNK`,
 *     `c5_sync_start_wifi()`, and `c5_sync_start_ble()` fail closed with zero fake state.
 */

#include "c5_tt_boot_mux.h"

#ifdef ESP_IDF_VERSION

#include <string.h>
#include "esp_event.h"
#include "esp_netif.h"
#include "esp_wifi.h"
#include "nvs_flash.h"
#if defined(CONFIG_BT_NIMBLE_ENABLED)
#include "host/ble_hs.h"
#include "services/gap/ble_svc_gap.h"
#endif

static esp_netif_t *s_c5_sta_netif = NULL;
static bool         s_c5_wifi_inited = false;

static int espidf_wifi_connect(void *user, const char *ssid, const char *pass, uint8_t band_ghz) {
    (void)user;
    if (!ssid || ssid[0] == '\0') {
        return C5_ERR_INVAL;
    }
    if (!s_c5_wifi_inited) {
        esp_err_t nvs_rc = nvs_flash_init();
        if (nvs_rc == ESP_ERR_NVS_NO_FREE_PAGES || nvs_rc == ESP_ERR_NVS_NEW_VERSION_FOUND) {
            (void)nvs_flash_erase();
            nvs_rc = nvs_flash_init();
        }
        if (nvs_rc != ESP_OK) {
            return C5_ERR_IO;
        }
        if (esp_netif_init() != ESP_OK) {
            return C5_ERR_IO;
        }
        (void)esp_event_loop_create_default();
        s_c5_sta_netif = esp_netif_create_default_wifi_sta();
        wifi_init_config_t init_cfg = WIFI_INIT_CONFIG_DEFAULT();
        if (esp_wifi_init(&init_cfg) != ESP_OK) {
            return C5_ERR_IO;
        }
        s_c5_wifi_inited = true;
    }

    wifi_config_t wcfg;
    memset(&wcfg, 0, sizeof(wcfg));
    strncpy((char *)wcfg.sta.ssid, ssid, sizeof(wcfg.sta.ssid) - 1u);
    if (pass) {
        strncpy((char *)wcfg.sta.password, pass, sizeof(wcfg.sta.password) - 1u);
    }

    if (esp_wifi_set_mode(WIFI_MODE_STA) != ESP_OK) {
        return C5_ERR_IO;
    }
#if ESP_IDF_VERSION >= ESP_IDF_VERSION_VAL(5, 4, 0)
    wifi_band_mode_t bmode = (band_ghz == 5u) ? WIFI_BAND_MODE_5G_ONLY
                           : (band_ghz == 2u) ? WIFI_BAND_MODE_2G_ONLY
                                              : WIFI_BAND_MODE_AUTO;
    (void)esp_wifi_set_band_mode(bmode);
#else
    (void)band_ghz;
#endif
    if (esp_wifi_set_config(WIFI_IF_STA, &wcfg) != ESP_OK ||
        esp_wifi_start() != ESP_OK ||
        esp_wifi_connect() != ESP_OK) {
        return C5_ERR_IO;
    }
    return C5_OK;
}

static int espidf_wifi_disconnect(void *user) {
    (void)user;
    if (!s_c5_wifi_inited) {
        return C5_OK;
    }
    (void)esp_wifi_disconnect();
    (void)esp_wifi_stop();
    return C5_OK;
}

static int espidf_wifi_get_ipv4(void *user, uint8_t out_ipv4[4]) {
    (void)user;
    if (!out_ipv4 || !s_c5_sta_netif) {
        return C5_ERR_IO;
    }
    esp_netif_ip_info_t ip_info;
    if (esp_netif_get_ip_info(s_c5_sta_netif, &ip_info) != ESP_OK || ip_info.ip.addr == 0u) {
        out_ipv4[0] = 0u;
        out_ipv4[1] = 0u;
        out_ipv4[2] = 0u;
        out_ipv4[3] = 0u;
        return C5_ERR_IO;
    }
    out_ipv4[0] = (uint8_t)(ip_info.ip.addr & 0xFFu);
    out_ipv4[1] = (uint8_t)((ip_info.ip.addr >> 8) & 0xFFu);
    out_ipv4[2] = (uint8_t)((ip_info.ip.addr >> 16) & 0xFFu);
    out_ipv4[3] = (uint8_t)((ip_info.ip.addr >> 24) & 0xFFu);
    return C5_OK;
}

static int espidf_ble_adv_start(void *user, const char *device_name) {
    (void)user;
#if defined(CONFIG_BT_NIMBLE_ENABLED)
    if (!device_name || device_name[0] == '\0') {
        return C5_ERR_INVAL;
    }
    (void)ble_svc_gap_device_name_set(device_name);
    struct ble_gap_adv_params adv_params;
    memset(&adv_params, 0, sizeof(adv_params));
    adv_params.conn_mode = BLE_GAP_CONN_MODE_UND;
    adv_params.disc_mode = BLE_GAP_DISC_MODE_GEN;
    return (ble_gap_adv_start(BLE_OWN_ADDR_PUBLIC, NULL, BLE_HS_FOREVER,
                              &adv_params, NULL, NULL) == 0)
               ? C5_OK
               : C5_ERR_IO;
#else
    (void)device_name;
    return C5_ERR_NO_RADIO;
#endif
}

static int espidf_ble_adv_stop(void *user) {
    (void)user;
#if defined(CONFIG_BT_NIMBLE_ENABLED)
    (void)ble_gap_adv_stop();
    return C5_OK;
#else
    return C5_ERR_NO_RADIO;
#endif
}

int c5_hal_bind_espidf_radio(c5_hal_t *hal) {
    if (!hal) {
        return C5_ERR_INVAL;
    }
    hal->wifi_connect    = espidf_wifi_connect;
    hal->wifi_disconnect = espidf_wifi_disconnect;
    hal->wifi_get_ipv4   = espidf_wifi_get_ipv4;
    hal->ble_adv_start   = espidf_ble_adv_start;
    hal->ble_adv_stop    = espidf_ble_adv_stop;
    return C5_OK;
}

#else /* !defined(ESP_IDF_VERSION) — standalone freestanding build */

int c5_hal_bind_espidf_radio(c5_hal_t *hal) {
    if (!hal) {
        return C5_ERR_INVAL;
    }
    hal->wifi_connect    = NULL;
    hal->wifi_disconnect = NULL;
    hal->wifi_get_ipv4   = NULL;
    hal->ble_adv_start   = NULL;
    hal->ble_adv_stop    = NULL;
    return C5_ERR_NO_RADIO;
}

#endif /* ESP_IDF_VERSION */
