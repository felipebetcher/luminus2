// found.c
// The search of binary_search.c, -1 where the key is absent, against
// `Found` of found.lus: ten million searches of nine numbers, for the keys 0
// to 799 in turn, the index found or 9 summed.

#include <stdint.h>

static int64_t search(const uint64_t *values, uint64_t count, uint64_t key) {
    uint64_t lower = 0;
    uint64_t upper = count;
    while (lower < upper) {
        uint64_t mid = lower + (upper - lower) / 2;
        uint64_t probe = values[mid];
        if (probe == key) {
            return (int64_t)mid;
        }
        if (probe > key) {
            upper = mid;
        } else {
            lower = mid + 1;
        }
    }
    return -1;
}

int main(void) {
    uint64_t numbers[9] = {0, 1, 2, 2, 4, 65, 83, 99, 782};
    uint64_t total = 0;
    for (uint64_t turn = 0; turn < 10000000; turn++) {
        int64_t found = search(numbers, 9, turn % 800);
        total += found < 0 ? 9 : (uint64_t)found;
    }
    return (int)(total % 256);
}
