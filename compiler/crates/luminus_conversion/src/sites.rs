//! A new site of the block in work, made by a rule where the driver
//! stands.
//!
//! Time: O(1). Space: one site and its spot.

use crate::layer::Converting;
use luminus_terms::Site;
use luminus_work::for_rules::WorkForRules;
use luminus_work::run::Wrong;

impl<'s> Converting<'s> {
    /// A new site of the block in work, kept with the spot the driver
    /// stands at, in the order made (`Check::sites_made`).
    ///
    /// # Errors
    ///
    /// None.
    pub(crate) fn new_site(&mut self) -> Result<Site, Wrong> {
        let site = self.work_mut().site();
        self.site_made(site);
        Ok(site)
    }
}
