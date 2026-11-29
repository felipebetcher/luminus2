//! A new site of the block in work, made by a rule where the driver
//! stands.
//!
//! Time: O(1). Space: one site and its spot.

use crate::check::Check;
use crate::work::run::Wrong;
use luminus_terms::Site;

impl<'s> Check<'s> {
    /// A new site of the block in work, kept with the spot the driver
    /// stands at, in the order made (`Check::sites_made`).
    ///
    /// # Errors
    ///
    /// None.
    pub(crate) fn new_site(&mut self) -> Result<Site, Wrong> {
        let site = self.work.site();
        self.sites_made.push((site, self.standing));
        Ok(site)
    }
}
