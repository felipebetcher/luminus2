// address.c
// The number of the cell's address read each turn, as address.lus.

#include <stdint.h>

int main(void) {
    uint64_t cell = 0;
    uint64_t total = 0;
    for (uint64_t turn = 0; turn < 10000000; turn++) {
        uint64_t low = (uintptr_t)&cell % 4096;
        cell = cell * 3 + turn;
        total += cell + low;
    }
    return (int)(total % 256);
}
