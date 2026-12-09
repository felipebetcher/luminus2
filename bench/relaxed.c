// relaxed.c
// Ten million relaxed loads of an atomic cell, summed, as relaxed.lus; its
// address is given to `keep` of kept.c, so that it escapes.

#include <stdatomic.h>
#include <stdint.h>

void keep(void *at);

static uint64_t summed(_Atomic uint64_t *cell) {
    uint64_t total = 0;
    for (uint64_t turn = 0; turn < 10000000; turn++) {
        total += atomic_load_explicit(cell, memory_order_relaxed);
    }
    return total;
}

int main(void) {
    _Atomic uint64_t cell = 0;
    keep((void *)&cell);
    return (int)(summed(&cell) % 256);
}
