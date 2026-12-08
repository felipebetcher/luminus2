#include <stdint.h>

uint64_t twice(uint64_t n);
uint64_t doubled(uint64_t n);

/* Calls each symbol of the root module by its name: 40 + 2. */
uint64_t through_c(uint64_t n) { return twice(n) + doubled(1); }
