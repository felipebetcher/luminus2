// jump.c
// Pointer jumping: 500 turns of two rounds over 65,536 nodes, as jump.lus.
// Each generation of weights and of successors is a block of its own.

#include "bench.h"

static void links(uint64_t *values, uint64_t count, uint64_t seed) {
    uint64_t x = seed;
    for (uint64_t i = 0; i < count; i++) {
        x = next(x);
        values[i] = (x >> 33) % count;
    }
}

static void round_of(const uint64_t *weight, const uint64_t *next, uint64_t *weight2, uint64_t *next2,
                     uint64_t count) {
    for (uint64_t i = 0; i < count; i++) {
        uint64_t k = next[i];
        weight2[i] = weight[i] + weight[k];
        next2[i] = next[k];
    }
}

int main(void) {
    uint64_t count = 65536;
    uint64_t turns = 500;
    uint64_t *weight = malloc(count * sizeof *weight);
    uint64_t *weight2 = malloc(count * sizeof *weight2);
    uint64_t *next = malloc(count * sizeof *next);
    uint64_t *next2 = malloc(count * sizeof *next2);
    if (weight == NULL || weight2 == NULL || next == NULL || next2 == NULL) {
        return 1;
    }
    random_u64(weight2, count, 2);
    random_u64(weight, count, 1);
    links(next2, count, 4);
    links(next, count, 3);
    uint64_t total = 0;
    for (uint64_t r = 0; r < turns; r++) {
        round_of(weight, next, weight2, next2, count);
        round_of(weight2, next2, weight, next, count);
        total += weight[r % count];
    }
    free(weight);
    free(weight2);
    free(next);
    free(next2);
    print_hex(total);
    return 0;
}
