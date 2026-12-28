// The indexed fixture prefix needs the pre-ZIP-215 verifier, not Zebra's
// Ed25519 rules. Link only with the legacy SDK's pinned libsodium 1.0.15.
#include <sodium.h>
#include <stdio.h>
#include <string.h>

int main(void) {
    unsigned char key[crypto_sign_PUBLICKEYBYTES];
    unsigned char signature[crypto_sign_BYTES];
    unsigned char message[32];
    if (sodium_init() < 0 || strcmp(sodium_version_string(), "1.0.15") != 0 ||
        fread(key, 1, sizeof key, stdin) != sizeof key ||
        fread(signature, 1, sizeof signature, stdin) != sizeof signature ||
        fread(message, 1, sizeof message, stdin) != sizeof message ||
        fgetc(stdin) != EOF || ferror(stdin)) {
        return 2;
    }
    const int valid = crypto_sign_verify_detached(signature, message, sizeof message, key) == 0;
    return putchar(valid ? '1' : '0') == EOF || fflush(stdout) != 0 ? 2 : 0;
}
