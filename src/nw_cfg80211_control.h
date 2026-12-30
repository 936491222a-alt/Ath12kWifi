/* Worker-only native control adapter. cfg80211 owns connection state. */
#ifndef NW_CFG80211_CONTROL_H
#define NW_CFG80211_CONTROL_H
#include "nw_control.h"
struct net_device;
struct nw_cfg80211_observer {
  void (*ready)(struct net_device *dev);
  void (*event)(unsigned operation, int status, const struct nw_control_view *view);
  void (*before_radio_stop)(void);
  void (*before_begin_attempt)(void);
  void (*before_sta_scan)(void);
};
void nw_cfg80211_observe(const struct nw_cfg80211_observer *observer);
struct net_device *nw_cfg80211_primary(void);
struct net_device *nw_cfg80211_primary_get(void);
void nw_cfg80211_primary_put(struct net_device *dev);
int nw_cfg80211_is_primary(const struct net_device *dev);
int nw_cfg80211_is_scanning(void);
/* Starting an attempt closes the old interface before changing its generation. */
int nw_cfg80211_begin_attempt(void);
int nw_cfg80211_interface_closed(void);
int nw_cfg80211_set_power(int enabled);
int nw_cfg80211_event_begin(struct nw_control_builder *builder, void *bytes, size_t size, unsigned operation, int status);
int nw_cfg80211_event_send(struct nw_control_builder *builder);
int nw_cfg80211_event_send_checked(struct nw_control_builder *builder, int (*allow)(void *context, int commit), void *context);
/* Consumes the start mark of the last scan started by cfg80211_scan(): whether a BSS was added or refreshed after that point. */
int nw_cfg80211_scan_cache_updated(struct net_device *dev, int success);
void nw_cfg80211_scan_cache_discard(void);
int nw_cfg80211_tx_external_eapol(const uint8_t *destination, const void *payload, size_t length, int no_encrypt);
int nw_cfg80211_tx_external_eapol_checked(const uint8_t *destination, const void *payload, size_t length, int no_encrypt,
                                          int (*allow)(void *context, int *no_encrypt_out), void *context);
void nw_mainline_note_external_eap_frame(void);
int nw_mainline_can_authorize_port(const uint8_t *bssid, uint64_t pmk_cookie, unsigned *epoch_out);
int nw_mainline_port_epoch_matches(const uint8_t *bssid, uint64_t pmk_cookie, unsigned expected_epoch);
int nw_mainline_commit_port_auth(const uint8_t *bssid, uint64_t pmk_cookie, unsigned expected_epoch);
int nw_mainline_port_is_authorized(const uint8_t *bssid, uint64_t pmk_cookie, unsigned expected_epoch);
uint64_t nw_mainline_begin_port_revoke(const uint8_t *bssid, unsigned session_epoch, unsigned *epoch_out);
void nw_mainline_end_port_revoke(uint64_t revoke_token);
void nw_mainline_force_port_teardown(const uint8_t *bssid, unsigned expected_epoch);
#endif
