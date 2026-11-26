# syntax=docker/dockerfile:1
# Mounted Linux developer checkout; dependency provisioning is distinct from verification.
FROM --platform=linux/amd64 ubuntu@sha256:78d4744ead1f5b19b04d0df558ab182a5300903900755e515b2ca4d10eb2044d

ENV DEBIAN_FRONTEND=noninteractive \
    RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo \
    CC=/usr/bin/clang-18 CXX=/usr/bin/clang++-18 LIBCLANG_PATH=/usr/lib/llvm-18/lib \
    PATH=/opt/cargo/bin:/opt/lean/bin:${PATH}

RUN apt-get update \
 && apt-get install -y --no-install-recommends build-essential ca-certificates clang-18 cmake curl git libclang-18-dev pkg-config python3 zstd \
 && rm -rf /var/lib/apt/lists/*
RUN curl -fsSL https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain 1.91.0
RUN curl -fSL -o /tmp/lean.tar.zst https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst \
 && echo '7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d  /tmp/lean.tar.zst' | sha256sum -c - \
 && mkdir -p /opt/lean \
 && tar --zstd -xf /tmp/lean.tar.zst -C /opt/lean --strip-components=1 \
 && rm /tmp/lean.tar.zst

WORKDIR /workspace
CMD ["python3", "tools/zpoon.py", "check"]
