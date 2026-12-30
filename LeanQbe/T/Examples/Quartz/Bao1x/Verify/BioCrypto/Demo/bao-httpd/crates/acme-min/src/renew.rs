/// Renewal policy and exponential backoff parameters.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RenewalPolicy {
    /// Renew if fewer than this many seconds remain before `not_after` (default: 30 days).
    pub renew_before_expiry_secs: u64,
    /// Numerator of lifetime fraction at which to renew (default: 2 of 3).
    pub lifetime_fraction_num: u64,
    /// Denominator of lifetime fraction at which to renew (default: 3).
    pub lifetime_fraction_den: u64,
    /// Initial failure backoff in milliseconds (default: 60_000 ms = 1 min).
    pub initial_backoff_ms: u64,
    /// Maximum failure backoff in milliseconds (default: 21_600_000 ms = 6 hours).
    pub max_backoff_ms: u64,
}

impl Default for RenewalPolicy {
    fn default() -> Self {
        Self {
            renew_before_expiry_secs: 30 * 86_400,
            lifetime_fraction_num: 2,
            lifetime_fraction_den: 3,
            initial_backoff_ms: 60_000,
            max_backoff_ms: 6 * 3_600_000,
        }
    }
}

/// Stateful certificate renewal scheduler with exponential failure backoff.
#[derive(Debug, Clone, Copy)]
pub struct RenewalScheduler {
    policy: RenewalPolicy,
    consecutive_failures: u32,
    next_retry_ms: u64,
}

impl RenewalScheduler {
    pub const fn new(policy: RenewalPolicy) -> Self {
        Self {
            policy,
            consecutive_failures: 0,
            next_retry_ms: 0,
        }
    }

    pub fn consecutive_failures(&self) -> u32 {
        self.consecutive_failures
    }

    /// Compute the Unix timestamp at which a certificate with `[not_before, not_after]`
    /// should begin renewal (2/3 lifetime or `< renew_before_expiry_secs` remaining).
    pub fn renewal_threshold_unix(&self, not_before: u64, not_after: u64) -> u64 {
        if not_after <= not_before {
            return not_after;
        }
        let lifetime = not_after - not_before;
        let den = self.policy.lifetime_fraction_den.max(1);
        let num = self.policy.lifetime_fraction_num.min(den);
        // Pure-u64 exact `(lifetime * num) / den` avoiding ~1.55 KiB RV32 `u128` divider (`Neon #41 Q3 #4`).
        let q = lifetime / den;
        let r = lifetime % den;
        let rem = match r.checked_mul(num) {
            Some(p) => p / den,
            // `Helium #120 LOW-3`: use `div_ceil` for a strict lower bound so absurd `den > 2^32`
            // policies renew slightly early rather than overshooting toward `not_after`.
            None => (r / den.div_ceil(num.max(1)).max(1)).min(r),
        };
        let frac_elapsed = q.saturating_mul(num).saturating_add(rem);
        let fraction_point = not_before.saturating_add(frac_elapsed);

        if lifetime <= self.policy.renew_before_expiry_secs {
            // Short-lived certificate (e.g. 6-day cert): renew at 2/3 lifetime rather than immediately.
            fraction_point
        } else {
            let before_expiry_point =
                not_after.saturating_sub(self.policy.renew_before_expiry_secs);
            fraction_point.min(before_expiry_point)
        }
    }

    /// Return `true` if a new ACME issuance/renewal should be started now.
    pub fn should_renew(
        &self,
        now_unix: Option<u64>,
        now_ms: u64,
        cert_validity: Option<(u64, u64)>,
    ) -> bool {
        if now_ms < self.next_retry_ms {
            return false;
        }
        let Some((not_before, not_after)) = cert_validity else {
            // No certificate provisioned yet — always issue.
            return true;
        };
        let Some(now) = now_unix else {
            // Have a cert, waiting for wall-clock sync before checking expiry.
            return false;
        };
        now >= self.renewal_threshold_unix(not_before, not_after)
    }

    /// Call when issuance/renewal succeeds to clear failure backoff.
    pub fn record_success(&mut self) {
        self.consecutive_failures = 0;
        self.next_retry_ms = 0;
    }

    /// Call when issuance/renewal fails; schedules exponential backoff and returns backoff duration (ms).
    pub fn record_failure(&mut self, now_ms: u64) -> u64 {
        let shift = self.consecutive_failures.min(20);
        let backoff = self
            .policy
            .initial_backoff_ms
            .saturating_mul(1u64 << shift)
            .min(self.policy.max_backoff_ms);
        self.consecutive_failures = self.consecutive_failures.saturating_add(1);
        self.next_retry_ms = now_ms.saturating_add(backoff);
        backoff
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renewal_at_two_thirds_and_30d() {
        let sched = RenewalScheduler::new(RenewalPolicy::default());
        // Standard 90-day Let's Encrypt cert
        let nb = 1_700_000_000u64;
        let na = nb + 90 * 86_400;
        assert_eq!(sched.renewal_threshold_unix(nb, na), nb + 60 * 86_400);
        assert!(!sched.should_renew(Some(nb + 59 * 86_400), 0, Some((nb, na))));
        assert!(sched.should_renew(Some(nb + 60 * 86_400), 0, Some((nb, na))));

        // Short-lived 6-day cert renews at day 4 (2/3), not immediately!
        let na_short = nb + 6 * 86_400;
        assert!(!sched.should_renew(Some(nb + 3 * 86_400), 0, Some((nb, na_short))));
        assert!(sched.should_renew(Some(nb + 4 * 86_400), 0, Some((nb, na_short))));
    }

    #[test]
    fn exponential_backoff_caps_and_resets() {
        let mut sched = RenewalScheduler::new(RenewalPolicy::default());
        assert_eq!(sched.record_failure(1_000), 60_000);
        assert!(!sched.should_renew(Some(0), 60_999, None));
        assert!(sched.should_renew(Some(0), 61_000, None));

        assert_eq!(sched.record_failure(61_000), 120_000);
        assert_eq!(sched.record_failure(181_000), 240_000);

        // Many failures cap at 6 hours
        for _ in 0..15 {
            let b = sched.record_failure(0);
            assert!(b <= 6 * 3_600_000);
        }
        assert_eq!(sched.record_failure(0), 6 * 3_600_000);

        sched.record_success();
        assert_eq!(sched.consecutive_failures(), 0);
        assert!(sched.should_renew(Some(0), 0, None));
    }
}
