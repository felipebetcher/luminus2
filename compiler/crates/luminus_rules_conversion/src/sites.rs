//! A new site of the block in work, made by a rule where the driver
//! stands.
//!
//! Time: O(1). Space: one site and its spot.

use crate::layer::Converting;
use luminus_rules_block_in_work::run::Wrong;
use luminus_terms::Site;

/// What of `sites.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait SitesForRules<'s> {
    /// A new site of the block in work, kept with the spot the driver
    /// stands at, in the order made (`Check::sites_made`).
    ///
    /// # Errors
    ///
    /// None.
    fn new_site(&mut self) -> Result<Site, Wrong>;
}

impl<'s> SitesForRules<'s> for Converting<'_, 's> {
    fn new_site(&mut self) -> Result<Site, Wrong> {
        let site = self.writer.site();
        self.work.site_made(site);
        Ok(site)
    }
}
