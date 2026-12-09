// kept.c
// An address kept where LLVM cannot see, linked beside a program and its C
// so that a cell whose address it is given escapes in both.

static void *volatile kept_address;

void keep(void *at) {
    kept_address = at;
}
