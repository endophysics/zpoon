/* Independent fixture producer: one unpadded OpenSSL state transition. */
#include <openssl/sha.h>
#include <stdio.h>

int main(void) {
    unsigned char block[SHA256_CBLOCK];
    size_t n;
    while ((n = fread(block, 1, sizeof block, stdin)) == sizeof block) {
        SHA256_CTX ctx;
        if (SHA256_Init(&ctx) != 1) return 1;
        SHA256_Transform(&ctx, block);
        for (size_t i = 0; i < 8; ++i) printf("%08lx", (unsigned long)ctx.h[i]);
        if (putchar('\n') == EOF) return 1;
    }
    return n || ferror(stdin) || fflush(stdout) == EOF;
}
