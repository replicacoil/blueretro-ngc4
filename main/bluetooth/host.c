/*
 * Copyright (c) 2019-2025, Jacques Gagnon
 * SPDX-License-Identifier: Apache-2.0
 */

#include <stdio.h>
#include <sys/stat.h>
#include <freertos/FreeRTOS.h>
#include <freertos/task.h>
#include <freertos/ringbuf.h>
#include <esp_system.h>
#include <esp_bt.h>
#include <esp_mac.h>
#include <esp_timer.h>
#include <driver/gpio.h>
#include "nvs.h"
#include "queue_bss.h"
#include "host.h"
#include "hci.h"
#include "l2cap.h"
#include "sdp.h"
#include "att_cfg.h"
#include "att_hid.h"
#include "smp.h"
#include "tools/util.h"
#include "debug.h"
#include "mon.h"
#include "system/fs.h"
#include "adapter/config.h"
#include "adapter/gameid.h"
#include "adapter/memory_card.h"
#include "adapter/wired/wired.h"
#include "adapter/hid_parser.h"
#include "bluetooth/hidp/ps.h"
#include "bluetooth/hidp/sw2.h"

#define BT_TX 0
#define BT_RX 1
/* Periodic feedback re-send, time based so it does not depend on the task loop period */
#define BT_FB_IDLE_REFRESH_US 300000 /* All devices, same as the old 30 loops x 10 ms */
#define BT_FB_RUMBLE_REFRESH_US 16000 /* Rumbling devices, same as PC_RUMBLE_REFRESH in SDL_hidapi_gamecube.c */
#define BT_FB_KEEPALIVE_MAX_QUEUED 0 /* Only queue a GameCube rumble packet when no other TX packet is waiting */
#define BT_FB_CONSOLE_SILENT_US 500000 /* Console stopped polling for this long: stop GameCube rumble */
#define BT_FB_FAST_TX_POLL 1 /* 1: poll the BT TX queue every tick while a GameCube pad rumbles, 0: every 10 ms */

enum {
    /* BT CTRL flags */
    BT_CTRL_READY = 0,
    BT_HOST_DBG_MODE,
    BT_TX_FAST,
};

struct bt_host_link_keys {
    uint32_t index;
    struct bt_hci_evt_link_key_notify link_keys[16];
} __packed;

struct bt_host_le_link_keys {
    uint32_t index;
    struct {
        bt_addr_le_t le_bdaddr;
        struct bt_smp_encrypt_info ltk;
        struct bt_smp_master_ident ident;
    } keys[16];
} __packed;

struct bt_hci_pkt bt_hci_pkt_tmp;

static struct bt_host_link_keys bt_host_link_keys = {0};
static struct bt_host_le_link_keys bt_host_le_link_keys = {0};
static RingbufHandle_t txq_hdl;
static struct bt_dev bt_dev_conf = {0};
static struct bt_dev bt_dev[BT_MAX_DEV] = {0};
static atomic_t bt_flags = 0;
/* One reassembly buffer per device, plus one extra slot at index BT_MAX_DEV for
 * the BLE config interface (bt_dev_conf), which lives outside bt_dev[]. A single
 * shared buffer interleaves fragments from two concurrently connected devices
 * into one another's frames.
 */
static uint32_t frag_size[BT_MAX_DEV + 1] = {0};
static uint32_t frag_offset[BT_MAX_DEV + 1] = {0};
static uint8_t frag_buf[BT_MAX_DEV + 1][1024];

static int32_t bt_host_load_bdaddr_from_nvs(void);
static int32_t bt_host_load_keys_from_file(struct bt_host_link_keys *data);
static int32_t bt_host_store_keys_on_file(struct bt_host_link_keys *data);
static int32_t bt_host_load_le_keys_from_file(struct bt_host_le_link_keys *data);
static int32_t bt_host_store_le_keys_on_file(struct bt_host_le_link_keys *data);
static void bt_host_acl_hdlr(struct bt_hci_pkt *bt_hci_acl_pkt, uint32_t len);
static void bt_host_tx_pkt_ready(void);
static int bt_host_rx_pkt(uint8_t *data, uint16_t len);
static void bt_host_task(void *param);

static esp_vhci_host_callback_t vhci_host_cb = {
    bt_host_tx_pkt_ready,
    bt_host_rx_pkt
};

static int32_t bt_host_load_bdaddr_from_nvs(void) {
    int32_t ret = -1;

    // uint8_t test_mac[6] = {0x48, 0xf1, 0xeb, 0xed, 0xf4, 0x1d};
    // test_mac[5] -= 2; /* Set base mac to BDADDR-2 so that BDADDR end up what we want */
    // esp_base_mac_addr_set(test_mac);
    // printf("# %s: Using NVS MAC\n", __FUNCTION__);
    // ret = 0;
    return ret;
}

static int32_t bt_host_load_keys_from_file(struct bt_host_link_keys *data) {
    struct stat st;
    int32_t ret = -1;

    if (stat(LINK_KEYS_FILE, &st) != 0) {
        printf("# %s: No link keys on SD. Creating...\n", __FUNCTION__);
        ret = bt_host_store_keys_on_file(data);
    }
    else {
        FILE *file = fopen(LINK_KEYS_FILE, "rb");
        if (file == NULL) {
            printf("# %s: failed to open file for reading\n", __FUNCTION__);
        }
        else {
            uint32_t count = fread((void *)data, sizeof(*data), 1, file);
            fclose(file);
            if (count == 1) {
                ret = 0;
            }
        }
    }
    return ret;
}

static int32_t bt_host_store_keys_on_file(struct bt_host_link_keys *data) {
    int32_t ret = -1;

    FILE *file = fopen(LINK_KEYS_FILE, "wb");
    if (file == NULL) {
        printf("# %s: failed to open file for writing\n", __FUNCTION__);
    }
    else {
        fwrite((void *)data, sizeof(*data), 1, file);
        fclose(file);
        ret = 0;
    }
    return ret;
}

static int32_t bt_host_load_le_keys_from_file(struct bt_host_le_link_keys *data) {
    struct stat st;
    int32_t ret = -1;

    if (stat(LE_LINK_KEYS_FILE, &st) != 0) {
        printf("# %s: No link keys on SD. Creating...\n", __FUNCTION__);
        ret = bt_host_store_le_keys_on_file(data);
    }
    else {
        FILE *file = fopen(LE_LINK_KEYS_FILE, "rb");
        if (file == NULL) {
            printf("# %s: failed to open file for reading\n", __FUNCTION__);
        }
        else {
            uint32_t count = fread((void *)data, sizeof(*data), 1, file);
            fclose(file);
            if (count == 1) {
                ret = 0;
            }
        }
    }
    return ret;
}

static int32_t bt_host_store_le_keys_on_file(struct bt_host_le_link_keys *data) {
    int32_t ret = -1;

    FILE *file = fopen(LE_LINK_KEYS_FILE, "wb");
    if (file == NULL) {
        printf("# %s: failed to open file for writing\n", __FUNCTION__);
    }
    else {
        fwrite((void *)data, sizeof(*data), 1, file);
        fclose(file);
        ret = 0;
    }
    return ret;
}

static void bt_tx_task(void *param) {
    size_t packet_len;
    uint8_t *packet;

    while(1) {
        /* TX packet from Q */
        if (atomic_test_bit(&bt_flags, BT_CTRL_READY)) {
            packet = (uint8_t *)xRingbufferReceive(txq_hdl, &packet_len, portMAX_DELAY);
            if (packet) {
                if (packet[0] == 0xFF) {
                    /* Internal wait packet */
                    vTaskDelay(packet[1] / portTICK_PERIOD_MS);
                }
                else {
                    bt_mon_tx((packet[0] == BT_HCI_H4_TYPE_CMD) ? BT_MON_CMD : BT_MON_ACL_TX,
                        packet + 1, packet_len - 1);
                    atomic_clear_bit(&bt_flags, BT_CTRL_READY);
                    esp_vhci_host_send_packet(packet, packet_len);
                }
                vRingbufferReturnItem(txq_hdl, (void *)packet);
            }
        }
        else {
#if BT_FB_FAST_TX_POLL
            /* Poll every tick while a GameCube pad rumbles, 10 ms otherwise */
            vTaskDelay(atomic_test_bit(&bt_flags, BT_TX_FAST) ? 1 : 10 / portTICK_PERIOD_MS);
#else
            vTaskDelay(10 / portTICK_PERIOD_MS);
#endif
        }
    }
}

/* Devices that need the rumble state re-sent continuously to keep it going */
static bool bt_fb_rumble_keepalive(struct bt_dev *device, struct bt_data *bt_data) {
    /* Only the Switch 2 NSO GameCube controller */
    return device->ids.type == BT_SW2 && bt_data->base.pid == SW2_GC_PID;
}

static void bt_fb_print_rumble_stats(uint32_t changes, uint32_t sent, uint32_t keepalive, uint32_t window_ms,
    const uint32_t *pkts, const int64_t *on_us) {
    printf("# rumble: %u changes, %u change packets, %u keep-alives in %u ms",
        (unsigned int)changes, (unsigned int)sent, (unsigned int)keepalive, (unsigned int)window_ms);
    /* Per pad (dN = BT device number): packets sent, and how long the host kept rumble on */
    for (uint32_t i = 0; i < BT_MAX_DEV; i++) {
        if (pkts[i]) {
            printf(" | d%u: %u pkts, on %u ms", (unsigned int)i, (unsigned int)pkts[i], (unsigned int)(on_us[i] / 1000));
        }
    }
    printf("\n");
}

static void bt_fb_task(void *param) {
    uint32_t *fb_len;
    struct raw_fb *fb_data = NULL;
    int64_t last_idle_tx = esp_timer_get_time();
    int64_t last_tx[BT_MAX_DEV] = {0};
    uint32_t pending_mask = 0; /* GameCube pads with a rumble change not sent yet */
    uint32_t next_dev = 0;
    uint8_t pend_q[2 * BT_MAX_DEV]; /* Pads with a pending rumble change, oldest first (room for stale entries) */
    uint32_t pend_cnt = 0;
    uint32_t dev_pkts[BT_MAX_DEV] = {0};
    int64_t dev_on_at[BT_MAX_DEV] = {0};
    int64_t dev_on_us[BT_MAX_DEV] = {0};
    uint32_t poll_seen[BT_MAX_DEV] = {0}; /* Console poll counter of each pad's port, last value seen */
    int64_t poll_seen_at[BT_MAX_DEV] = {0};
    uint32_t stat_changes = 0;
    uint32_t stat_sent = 0;
    uint32_t stat_keepalive = 0;
    bool was_active = false;
    int64_t last_stat = last_idle_tx;

    while(1) {
        bool force_tx = false;
        bool rumble_active = false;
        bool gc_present = false; /* A Switch 2 GameCube pad is connected */
        int64_t now;

        /* Drop queue entries that were already sent, or belong to a pad that is gone */
        {
            uint32_t n = 0;

            for (uint32_t k = 0; k < pend_cnt; k++) {
                if (pending_mask & (1U << pend_q[k])) {
                    pend_q[n++] = pend_q[k];
                }
            }
            pend_cnt = n;
        }

        /* Look for rumble/led feedback data */
        while ((fb_data = (struct raw_fb *)queue_bss_dequeue(wired_adapter.input_q_hdl, &fb_len))) {
            struct bt_dev *device = NULL;
            struct bt_data *bt_data = NULL;

            bt_host_get_active_dev_from_out_idx(fb_data->header.wired_id, &device);
            if (device) {
                bt_data = &bt_adapter.data[device->ids.id];
            }

            switch (fb_data->header.type) {
                case FB_TYPE_MEM_WRITE:
                    mc_storage_update();
                    break;
                case FB_TYPE_STATUS_LED:
                case FB_TYPE_PLAYER_LED:
                    if (device && device->ids.subtype == BT_PS5_DS) {
                        /* We need to clear LEDs before setting them */
                        struct bt_hidp_ps5_set_conf ps5_clear_led = {
                            .conf0 = 0x02,
                            .conf1 = 0x08,
                        };
                        bt_hid_cmd_ps_set_conf(device, (void *)&ps5_clear_led);
                    }
                    /* Fallthrough */
                case FB_TYPE_RUMBLE:
                    if (bt_data) {
                        adapter_bridge_fb(fb_data, bt_data);
                        if (fb_data->header.type == FB_TYPE_RUMBLE && bt_fb_rumble_keepalive(device, bt_data)) {
                            /* GameCube pad rumble: only this pad has a new state to send */
                            uint32_t idx = (uint32_t)(device - bt_dev);

                            if (!(pending_mask & (1U << idx))) {
                                pend_q[pend_cnt++] = idx;
                            }
                            pending_mask |= 1U << idx;
                            stat_changes++;
                        }
                        else {
                            force_tx = true;
                        }
                    }
                    break;
                case FB_TYPE_GAME_ID:
                    if (gid_update(fb_data)) {
                        config_init(GAMEID_CFG);
                    }
                    break;
                case FB_TYPE_SYS_ID:
                    if (gid_update_sys(fb_data)) {
                        config_init(GAMEID_CFG);
                    }
                    break;
                default:
                    break;
            }
            queue_bss_return(wired_adapter.input_q_hdl, (uint8_t *)fb_data, fb_len);
        }

        now = esp_timer_get_time();

        if (force_tx || (now - last_idle_tx) >= BT_FB_IDLE_REFRESH_US) {
            /* TX feedback to all devices on change, and every 300 ms otherwise */
            for (uint32_t i = 0; i < BT_MAX_DEV; i++) {
                struct bt_dev *device = &bt_dev[i];

                if (atomic_test_bit(&device->flags, BT_DEV_HID_INIT_DONE)) {
                    struct bt_data *bt_data = &bt_adapter.data[device->ids.id];

                    bt_hid_feedback(device, bt_data->base.output);
                    last_tx[i] = now;
                    pending_mask &= ~(1U << i);
                }
            }
            last_idle_tx = now;
        }

        /* Console watchdog: the console polls every port about 60 times per second. If the polls stop
         * (console off or reset) while a GameCube pad is rumbling, no "off" will ever arrive, so stop it here. */
        for (uint32_t i = 0; i < BT_MAX_DEV; i++) {
            struct bt_dev *device = &bt_dev[i];

            if (atomic_test_bit(&device->flags, BT_DEV_HID_INIT_DONE) &&
                device->ids.out_idx >= 0 && device->ids.out_idx < WIRED_MAX_DEV) {
                struct bt_data *bt_data = &bt_adapter.data[device->ids.id];
                uint32_t polls = wired_adapter.data[device->ids.out_idx].frame_cnt;

                if (polls != poll_seen[i]) {
                    poll_seen[i] = polls;
                    poll_seen_at[i] = now;
                }
                else if (bt_data->base.rumble_on && bt_fb_rumble_keepalive(device, bt_data) &&
                         (now - poll_seen_at[i]) >= BT_FB_CONSOLE_SILENT_US) {
                    struct raw_fb stop = {0};

                    stop.header.wired_id = (uint8_t)device->ids.out_idx;
                    stop.header.type = FB_TYPE_RUMBLE;
                    stop.header.data_len = 0;
                    adapter_bridge_fb(&stop, bt_data);
                    if (!(pending_mask & (1U << i))) {
                        pend_q[pend_cnt++] = i;
                    }
                    pending_mask |= 1U << i;
                    printf("# console silent, rumble stopped on dev %u\n", (unsigned int)i);
                }
            }
        }

        /* GameCube pads: keep at most one rumble packet waiting in the BT TX queue and always send the
         * newest state, so a burst of changes on several pads can not build up a backlog. A pad with a
         * rumble change goes first, then the pads that are due for a keep-alive, round robin. */
        UBaseType_t txq_waiting = 0;
        int32_t pick = -1;
        bool pick_is_change = false;

        vRingbufferGetInfo(txq_hdl, NULL, NULL, NULL, NULL, &txq_waiting);

        for (uint32_t i = 0; i < BT_MAX_DEV; i++) {
            struct bt_dev *device = &bt_dev[i];

            if (!atomic_test_bit(&device->flags, BT_DEV_HID_INIT_DONE)) {
                pending_mask &= ~(1U << i);
            }
            else {
                struct bt_data *bt_data = &bt_adapter.data[device->ids.id];

                if (bt_fb_rumble_keepalive(device, bt_data)) {
                    gc_present = true;
                    if (bt_data->base.rumble_on) {
                        rumble_active = true;
                    }
                }
            }
        }
        if (pending_mask) {
            rumble_active = true;
        }

        if (txq_waiting <= BT_FB_KEEPALIVE_MAX_QUEUED) {
            while (pend_cnt && pick < 0) {
                uint32_t i = pend_q[0];

                pend_cnt--;
                for (uint32_t k = 0; k < pend_cnt; k++) {
                    pend_q[k] = pend_q[k + 1];
                }
                if (pending_mask & (1U << i)) {
                    pick = i;
                    pick_is_change = true;
                }
            }
            for (uint32_t k = 0; k < BT_MAX_DEV && pick < 0; k++) {
                uint32_t i = (next_dev + k) % BT_MAX_DEV;
                struct bt_dev *device = &bt_dev[i];

                if (atomic_test_bit(&device->flags, BT_DEV_HID_INIT_DONE)) {
                    struct bt_data *bt_data = &bt_adapter.data[device->ids.id];

                    if (bt_data->base.rumble_on && bt_fb_rumble_keepalive(device, bt_data) &&
                        (now - last_tx[i]) >= BT_FB_RUMBLE_REFRESH_US) {
                        pick = i;
                    }
                }
            }
            if (pick >= 0) {
                struct bt_dev *device = &bt_dev[pick];

                bt_hid_feedback(device, bt_adapter.data[device->ids.id].base.output);
                last_tx[pick] = now;
                pending_mask &= ~(1U << pick);
                next_dev = pick + 1;
                dev_pkts[pick]++;
                if (pick_is_change) {
                    stat_sent++;
                    if (bt_adapter.data[device->ids.id].base.rumble_on) {
                        dev_on_at[pick] = now;
                    }
                    else if (dev_on_at[pick]) {
                        dev_on_us[pick] = now - dev_on_at[pick];
                        dev_on_at[pick] = 0;
                    }
                }
                else {
                    stat_keepalive++;
                }
            }
        }

        /* Report what really went out: once per second while rumbling, and when a rumble burst ends */
        if (!rumble_active || (now - last_stat) >= 1000000) {
            if (rumble_active || (was_active && (stat_changes || stat_sent || stat_keepalive))) {
                bt_fb_print_rumble_stats(stat_changes, stat_sent, stat_keepalive, (uint32_t)((now - last_stat) / 1000),
                    dev_pkts, dev_on_us);
            }
            stat_changes = 0;
            stat_sent = 0;
            stat_keepalive = 0;
            for (uint32_t i = 0; i < BT_MAX_DEV; i++) {
                dev_pkts[i] = 0;
                dev_on_us[i] = 0;
            }
            last_stat = now;
        }
        was_active = rumble_active;

#if BT_FB_FAST_TX_POLL
        /* Let the TX task poll every tick while a GameCube pad rumbles */
        if (rumble_active) {
            atomic_set_bit(&bt_flags, BT_TX_FAST);
        }
        else {
            atomic_clear_bit(&bt_flags, BT_TX_FAST);
        }
#endif

        /* Wake at each tick (1 ms with CONFIG_FREERTOS_HZ=1000) while a GameCube pad is connected, so a rumble
         * "on" is not held back by up to 10 ms of idle sleep while the "off" is not. 10 ms without such a pad. */
        vTaskDelay((rumble_active || gc_present) ? 1 : pdMS_TO_TICKS(10));
    }
}

static void bt_host_task(void *param) {
    while (1) {
        /* Per device housekeeping */
        for (uint32_t i = 0; i < BT_MAX_DEV; i++) {
            struct bt_dev *device = &bt_dev[i];
            struct bt_data *bt_data = &bt_adapter.data[i];

            /* Parse SDP data if available */
            if (atomic_test_bit(&device->flags, BT_DEV_DEVICE_FOUND)) {
                if (atomic_test_bit(&device->flags, BT_DEV_SDP_DATA)) {
                    int32_t old_type = device->ids.type;

                    bt_sdp_parser(bt_data);
                    if (old_type != device->ids.type) {
                        if (atomic_test_bit(&device->flags, BT_DEV_HID_INTR_READY)) {
                            bt_hid_init(device);
                        }
                    }
                    atomic_clear_bit(&device->flags, BT_DEV_SDP_DATA);
                }
            }
        }

        /* Update turbo mask for parallel system */
        wired_para_turbo_mask_hdlr();

#ifdef CONFIG_BLUERETRO_ADAPTER_RUMBLE_DBG
    adapter_toggle_fb(0, 150000,
        wired_adapter.data[0].output[16], wired_adapter.data[0].output[17]);
#endif

        vTaskDelay(20 / portTICK_PERIOD_MS);
    }
}

static void bt_host_acl_hdlr(struct bt_hci_pkt *bt_hci_acl_pkt, uint32_t len) {
    struct bt_dev *device = NULL;
    struct bt_hci_pkt *pkt = bt_hci_acl_pkt;
    uint32_t pkt_len = len;
    int32_t dev_idx = bt_host_get_dev_from_handle(pkt->acl_hdr.handle, &device);
    /* Handles we do not recognise (the BLE config interface) reassemble into the
     * spare slot so they never share a buffer with a connected controller.
     */
    uint32_t frag_idx = (dev_idx < 0) ? BT_MAX_DEV : (uint32_t)dev_idx;

    if (bt_acl_flags(pkt->acl_hdr.handle) == BT_ACL_CONT) {
        if ((frag_offset[frag_idx] + pkt->acl_hdr.len) > sizeof(frag_buf[0])) {
            printf("# %s frag overflow on idx %ld, dropping\n", __FUNCTION__, frag_idx);
            frag_offset[frag_idx] = 0;
            frag_size[frag_idx] = 0;
            return;
        }
        memcpy(frag_buf[frag_idx] + frag_offset[frag_idx],
            (void *)pkt + BT_HCI_H4_HDR_SIZE + BT_HCI_ACL_HDR_SIZE, pkt->acl_hdr.len);
        frag_offset[frag_idx] += pkt->acl_hdr.len;
        if (frag_offset[frag_idx] < frag_size[frag_idx]) {
            return;
        }
        pkt = (struct bt_hci_pkt *)frag_buf[frag_idx];
        pkt_len = frag_size[frag_idx];
    }
    if (bt_acl_flags(pkt->acl_hdr.handle) == BT_ACL_START
        && (pkt_len - (BT_HCI_H4_HDR_SIZE + BT_HCI_ACL_HDR_SIZE + sizeof(struct bt_l2cap_hdr))) < pkt->l2cap_hdr.len) {
        if (pkt_len > sizeof(frag_buf[0])) {
            printf("# %s frag start too large on idx %ld, dropping\n", __FUNCTION__, frag_idx);
            return;
        }
        memcpy(frag_buf[frag_idx], (void *)pkt, pkt_len);
        frag_offset[frag_idx] = pkt_len;
        frag_size[frag_idx] = pkt->l2cap_hdr.len + BT_HCI_H4_HDR_SIZE + BT_HCI_ACL_HDR_SIZE + sizeof(struct bt_l2cap_hdr);
        return;
    }

    if (device == NULL) {
        if (pkt->l2cap_hdr.cid == BT_L2CAP_CID_ATT) {
            bt_att_cfg_hdlr(&bt_dev_conf, pkt, pkt_len);
        }
        else {
            printf("# %s dev NULL!\n", __FUNCTION__);
        }
        return;
    }

    if (pkt->l2cap_hdr.cid == BT_L2CAP_CID_BR_SIG) {
        bt_l2cap_sig_hdlr(device, pkt);
    }
    else if (pkt->l2cap_hdr.cid == BT_L2CAP_CID_ATT) {
        bt_att_hid_hdlr(device, pkt, pkt_len);
    }
    else if (pkt->l2cap_hdr.cid == BT_L2CAP_CID_LE_SIG) {
        bt_l2cap_le_sig_hdlr(device, pkt, pkt_len);
    }
    else if (pkt->l2cap_hdr.cid == BT_L2CAP_CID_SMP) {
        bt_smp_hdlr(device, pkt, pkt_len);
    }
    else if (pkt->l2cap_hdr.cid == device->sdp_tx_chan.scid ||
        pkt->l2cap_hdr.cid == device->sdp_rx_chan.scid) {
        bt_sdp_hdlr(device, pkt);
    }
    else if (pkt->l2cap_hdr.cid == device->ctrl_chan.scid ||
        pkt->l2cap_hdr.cid == device->intr_chan.scid) {
        bt_hid_hdlr(device, pkt, pkt_len);
    }
}

/*
 * @brief: BT controller callback function, used to notify the upper layer that
 *         controller is ready to receive command
 */
static void bt_host_tx_pkt_ready(void) {
    atomic_set_bit(&bt_flags, BT_CTRL_READY);
}

/*
 * @brief: BT controller callback function, to transfer data packet to upper
 *         controller is ready to receive command
 */
static int bt_host_rx_pkt(uint8_t *data, uint16_t len) {
    struct bt_hci_pkt *bt_hci_pkt = (struct bt_hci_pkt *)data;
    bt_mon_tx((bt_hci_pkt->h4_hdr.type == BT_HCI_H4_TYPE_EVT) ? BT_MON_EVT : BT_MON_ACL_RX,
        data + 1, len - 1);

#ifdef CONFIG_BLUERETRO_BT_TIMING_TESTS
    if (atomic_test_bit(&bt_flags, BT_HOST_DBG_MODE)) {
        bt_dbg(data, len);
    }
    else {
#endif
    switch(bt_hci_pkt->h4_hdr.type) {
        case BT_HCI_H4_TYPE_ACL:
            bt_host_acl_hdlr(bt_hci_pkt, len);
            break;
        case BT_HCI_H4_TYPE_EVT:
            bt_hci_evt_hdlr(bt_hci_pkt);
            break;
        default:
            printf("# %s unsupported packet type: 0x%02X\n", __FUNCTION__, bt_hci_pkt->h4_hdr.type);
            break;
    }
#ifdef CONFIG_BLUERETRO_BT_TIMING_TESTS
    }
#endif

    return 0;
}

uint32_t bt_host_get_flag_dev_cnt(uint32_t flag) {
    uint32_t cnt = 0;
    for (uint32_t i = 0; i < BT_MAX_DEV; i++) {
        if (atomic_test_bit(&bt_dev[i].flags, flag)) {
            cnt++;
        }
    }
    return cnt;
}

void bt_host_disconnect_all(void) {
    printf("# %s BOOT SW pressed, DISCONN all devices!\n", __FUNCTION__);
    for (uint32_t i = 0; i < BT_MAX_DEV; i++) {
        if (atomic_test_bit(&bt_dev[i].flags, BT_DEV_DEVICE_FOUND)) {
            bt_hci_disconnect(&bt_dev[i]);
        }
    }
}

int32_t bt_host_get_new_dev(struct bt_dev **device) {
    for (uint32_t i = 0; i < BT_MAX_DEV; i++) {
        if (!atomic_test_bit(&bt_dev[i].flags, BT_DEV_DEVICE_FOUND)) {
            *device = &bt_dev[i];
            return i;
        }
    }
    return -1;
}

int32_t bt_host_get_active_dev(struct bt_dev **device) {
    for (uint32_t i = 0; i < BT_MAX_DEV; i++) {
        if (atomic_test_bit(&bt_dev[i].flags, BT_DEV_DEVICE_FOUND)) {
            *device = &bt_dev[i];
            return i;
        }
    }
    return -1;
}

int32_t bt_host_get_hid_init_dev(struct bt_dev **device) {
    for (uint32_t i = 0; i < BT_MAX_DEV; i++) {
        if (atomic_test_bit(&bt_dev[i].flags, BT_DEV_HID_INIT_DONE)) {
            *device = &bt_dev[i];
            return i;
        }
    }
    return -1;
}

int32_t bt_host_get_dev_from_bdaddr(uint8_t *bdaddr, struct bt_dev **device) {
    for (uint32_t i = 0; i < BT_MAX_DEV; i++) {
        if (atomic_test_bit(&bt_dev[i].flags, BT_DEV_DEVICE_FOUND) && memcmp((void *)bdaddr, bt_dev[i].remote_bdaddr, 6) == 0) {
            *device = &bt_dev[i];
            return i;
        }
    }
    return -1;
}

int32_t bt_host_get_dev_from_handle(uint16_t handle, struct bt_dev **device) {
    for (uint32_t i = 0; i < BT_MAX_DEV; i++) {
        if (atomic_test_bit(&bt_dev[i].flags, BT_DEV_DEVICE_FOUND) && bt_acl_handle(handle) == bt_dev[i].acl_handle) {
            *device = &bt_dev[i];
            return i;
        }
    }
    return -1;
}

int32_t bt_host_get_dev_from_id(uint8_t id, struct bt_dev **device) {
    if (id < BT_MAX_DEV) {
        *device = &bt_dev[id];
        return id;
    }
    return -1;
}

int32_t bt_host_get_dev_from_out_idx(uint8_t out_idx, struct bt_dev **device) {
    for (uint32_t i = 0; i < BT_MAX_DEV; i++) {
        if (bt_dev[i].ids.out_idx == out_idx) {
            *device = &bt_dev[i];
            return i;
        }
    }
    return -1;
}

int32_t bt_host_get_active_dev_from_out_idx(uint8_t out_idx, struct bt_dev **device) {
    for (uint32_t i = 0; i < BT_MAX_DEV; i++) {
        if (atomic_test_bit(&bt_dev[i].flags, BT_DEV_HID_INIT_DONE) && bt_dev[i].ids.out_idx == out_idx) {
            *device = &bt_dev[i];
            return i;
        }
    }
    return -1;
}

int32_t bt_host_get_dev_conf(struct bt_dev **device) {
    *device = &bt_dev_conf;
    return 0;
}

void bt_host_reset_dev(struct bt_dev *device) {
    int32_t dev_id = 0;

    for (; dev_id < BT_MAX_DEV; dev_id++) {
        if (device == &bt_dev[dev_id]) {
            goto reset_dev;
        }
    }
    return;

reset_dev:
    adapter_init_buffer(dev_id);
    memset(bt_adapter.data[dev_id].raw_src_mappings, 0, sizeof(*bt_adapter.data[0].raw_src_mappings) * REPORT_MAX);
    memset(bt_adapter.data[dev_id].reports, 0, sizeof(bt_adapter.data[0].reports));
    memset(&bt_adapter.data[dev_id].base, 0, sizeof(bt_adapter.data[0].base));
    memset(device, 0, sizeof(*device));

    device->ids.id = dev_id;
    device->ids.out_idx = dev_id;
    device->ids.type = BT_NONE;
    device->ids.subtype = BT_SUBTYPE_DEFAULT;
    bt_adapter.data[dev_id].base.pids = &device->ids;
}

void bt_host_q_wait_pkt(uint32_t ms) {
    uint8_t packet[2] = {0xFF, ms};

    bt_host_txq_add(packet, sizeof(packet));
}

int32_t bt_host_init(void) {
    int32_t ret;

#ifdef CONFIG_BLUERETRO_BT_TIMING_TESTS
    gpio_config_t io_conf = {0};
    io_conf.intr_type = GPIO_INTR_DISABLE;
    io_conf.mode = GPIO_MODE_OUTPUT;
    io_conf.pull_down_en = GPIO_PULLDOWN_DISABLE;
    io_conf.pull_up_en = GPIO_PULLUP_ENABLE;
    io_conf.pin_bit_mask = 1ULL << 26;
    gpio_config(&io_conf);
    gpio_set_level(26, 1);
#endif

    bt_host_load_bdaddr_from_nvs();

    bt_mon_init();

    esp_bt_controller_config_t bt_cfg = BT_CONTROLLER_INIT_CONFIG_DEFAULT();

    if ((ret = esp_bt_controller_init(&bt_cfg)) != ESP_OK) {
        printf("# Bluetooth controller initialize failed: %s", esp_err_to_name(ret));
        return ret;
    }

    if ((ret = esp_bt_controller_enable(ESP_BT_MODE_BTDM)) != ESP_OK) {
        printf("# Bluetooth controller enable failed: %s", esp_err_to_name(ret));
        return ret;
    }

    esp_vhci_host_register_callback(&vhci_host_cb);

    bt_host_tx_pkt_ready();

    txq_hdl = xRingbufferCreate(256*8, RINGBUF_TYPE_NOSPLIT);
    if (txq_hdl == NULL) {
        printf("# Failed to create txq ring buffer\n");
        return -1;
    }

    bt_host_load_keys_from_file(&bt_host_link_keys);
    bt_host_load_le_keys_from_file(&bt_host_le_link_keys);

    xTaskCreatePinnedToCore(&bt_host_task, "bt_host_task", 3072, NULL, 5, NULL, 0);
    xTaskCreatePinnedToCore(&bt_fb_task, "bt_fb_task", 3072, NULL, 10, NULL, 0);
    xTaskCreatePinnedToCore(&bt_tx_task, "bt_tx_task", 2048, NULL, 11, NULL, 0);

    if (bt_hci_init()) {
        printf("# HCI init fail.\n");
        return -1;
    }

    return ret;
}

int32_t bt_host_txq_add(uint8_t *packet, uint32_t packet_len) {
#ifdef CONFIG_BLUERETRO_QEMU
    return 0;
#else
    UBaseType_t ret = xRingbufferSend(txq_hdl, (void *)packet, packet_len, portMAX_DELAY);
    if (ret != pdTRUE) {
        printf("# %s txq full!\n", __FUNCTION__);
    }
    return (ret == pdTRUE ? 0 : -1);
#endif
}

int32_t bt_host_load_link_key(struct bt_hci_cp_link_key_reply *link_key_reply) {
    int32_t ret = -1;
    for (uint32_t i = 0; i < ARRAY_SIZE(bt_host_link_keys.link_keys); i++) {
        if (memcmp((void *)&link_key_reply->bdaddr, (void *)&bt_host_link_keys.link_keys[i].bdaddr, sizeof(link_key_reply->bdaddr)) == 0) {
            memcpy((void *)link_key_reply->link_key, &bt_host_link_keys.link_keys[i].link_key, sizeof(link_key_reply->link_key));
            ret = 0;
        }
    }
    return ret;
}

int32_t bt_host_store_link_key(struct bt_hci_evt_link_key_notify *link_key_notify) {
    int32_t ret = -1;
    uint32_t index = bt_host_link_keys.index;
    for (uint32_t i = 0; i < ARRAY_SIZE(bt_host_link_keys.link_keys); i++) {
        if (memcmp((void *)&link_key_notify->bdaddr, (void *)&bt_host_link_keys.link_keys[i].bdaddr, sizeof(link_key_notify->bdaddr)) == 0) {
            index = i;
        }
    }
    memcpy((void *)&bt_host_link_keys.link_keys[index], (void *)link_key_notify, sizeof(bt_host_link_keys.link_keys[0]));
    if (index == bt_host_link_keys.index) {
        bt_host_link_keys.index++;
        bt_host_link_keys.index &= 0xF;
    }
    ret = bt_host_store_keys_on_file(&bt_host_link_keys);
    return ret;
}

void bt_host_clear_le_ltk(bt_addr_le_t *le_bdaddr) {
    for (uint32_t i = 0; i < ARRAY_SIZE(bt_host_le_link_keys.keys); i++) {
        if (memcmp((void *)le_bdaddr, (void *)&bt_host_le_link_keys.keys[i].le_bdaddr, sizeof(*le_bdaddr)) == 0) {
            memset(&bt_host_le_link_keys.keys[i].le_bdaddr, 0, sizeof(bt_host_le_link_keys.keys[0].le_bdaddr));
            memset(&bt_host_le_link_keys.keys[i].ltk, 0, sizeof(bt_host_le_link_keys.keys[i].ltk));
            memset(&bt_host_le_link_keys.keys[i].ident, 0, sizeof(bt_host_le_link_keys.keys[i].ident));
        }
    }
    bt_host_store_le_keys_on_file(&bt_host_le_link_keys);
}

int32_t bt_host_load_le_ltk(bt_addr_le_t *le_bdaddr, struct bt_smp_encrypt_info *encrypt_info, struct bt_smp_master_ident *master_ident) {
    int32_t ret = -1;
    for (uint32_t i = 0; i < ARRAY_SIZE(bt_host_le_link_keys.keys); i++) {
        if (memcmp((void *)le_bdaddr, (void *)&bt_host_le_link_keys.keys[i].le_bdaddr, sizeof(*le_bdaddr)) == 0) {
            if (encrypt_info) {
                memcpy((void *)encrypt_info, &bt_host_le_link_keys.keys[i].ltk, sizeof(*encrypt_info));
            }
            if (master_ident) {
                memcpy((void *)master_ident, &bt_host_le_link_keys.keys[i].ident, sizeof(*master_ident));
            }
            ret = 0;
        }
    }
    return ret;
}

int32_t bt_host_store_le_ltk(bt_addr_le_t *le_bdaddr, struct bt_smp_encrypt_info *encrypt_info) {
    int32_t ret = -1;
    uint32_t index = bt_host_le_link_keys.index;
    for (uint32_t i = 0; i < ARRAY_SIZE(bt_host_le_link_keys.keys); i++) {
        if (memcmp((void *)le_bdaddr, (void *)&bt_host_le_link_keys.keys[i].le_bdaddr, sizeof(*le_bdaddr)) == 0) {
            index = i;
        }
    }
    memcpy((void *)&bt_host_le_link_keys.keys[index].ltk, (void *)encrypt_info, sizeof(bt_host_le_link_keys.keys[0].ltk));
    memcpy((void *)&bt_host_le_link_keys.keys[index].le_bdaddr, (void *)le_bdaddr, sizeof(bt_host_le_link_keys.keys[0].le_bdaddr));
    if (index == bt_host_le_link_keys.index) {
        bt_host_le_link_keys.index++;
        bt_host_le_link_keys.index &= 0xF;
    }
    ret = bt_host_store_le_keys_on_file(&bt_host_le_link_keys);
    return ret;
}

int32_t bt_host_store_le_ident(bt_addr_le_t *le_bdaddr, struct bt_smp_master_ident *master_ident) {
    int32_t ret = -1;
    uint32_t index = bt_host_le_link_keys.index;
    for (uint32_t i = 0; i < ARRAY_SIZE(bt_host_le_link_keys.keys); i++) {
        if (memcmp((void *)le_bdaddr, (void *)&bt_host_le_link_keys.keys[i].le_bdaddr, sizeof(*le_bdaddr)) == 0) {
            index = i;
        }
    }
    memcpy((void *)&bt_host_le_link_keys.keys[index].ident, (void *)master_ident, sizeof(bt_host_le_link_keys.keys[0].ident));
    memcpy((void *)&bt_host_le_link_keys.keys[index].le_bdaddr, (void *)le_bdaddr, sizeof(bt_host_le_link_keys.keys[0].le_bdaddr));
    if (index == bt_host_le_link_keys.index) {
        bt_host_le_link_keys.index++;
        bt_host_le_link_keys.index &= 0xF;
    }
    ret = bt_host_store_le_keys_on_file(&bt_host_le_link_keys);
    return ret;
}

int32_t bt_host_get_next_accept_le_bdaddr(bt_addr_le_t *le_bdaddr) {
    static uint32_t index = 0;
    while (index < ARRAY_SIZE(bt_host_le_link_keys.keys)) {
        if (bt_addr_le_cmp(&bt_host_le_link_keys.keys[index].le_bdaddr, BT_ADDR_LE_ANY) != 0) {
            bt_addr_le_copy(le_bdaddr, &bt_host_le_link_keys.keys[index].le_bdaddr);
            index++;
            return 0;
        }
        index++;
    }
    return -1;
}

void bt_host_bridge(struct bt_dev *device, uint8_t report_id, uint8_t *data, uint32_t len) {
    struct bt_data *bt_data = &bt_adapter.data[device->ids.id];
    uint32_t report_type = PAD;

#ifdef CONFIG_BLUERETRO_BT_TIMING_TESTS
    atomic_set_bit(&bt_flags, BT_HOST_DBG_MODE);
    bt_dbg_init(device->ids.type);
#else
#ifdef CONFIG_BLUERETRO_RAW_REPORT_DUMP
    printf("# ");
    for (uint32_t i = 0; i < len; i++) {
        printf("%02X ", data[i]);
    }
    printf("\n");
#else
    if (device->ids.type == BT_HID_GENERIC) {
        struct hid_report *report = hid_parser_get_report(device->ids.id, report_id);
        if (report == NULL || report->type == REPORT_NONE) {
            return;
        }
        bt_data->base.report_type = report_type = report->type;
        len = report->len;
        if (report_id != bt_data->base.report_id) {
            atomic_clear_bit(&bt_data->base.flags[report_type], BT_INIT);
        }
    }
    if (atomic_test_bit(&bt_data->base.flags[report_type], BT_INIT) || bt_data->base.report_cnt > 1) {
        bt_data->base.report_id = report_id;
        bt_data->base.input = data;
        bt_data->base.input_len = len;
        adapter_bridge(bt_data);
    }
    bt_data->base.report_cnt++;
#endif
#endif
}
