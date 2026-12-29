#!/usr/bin/env bash
# Provision the archived 2.0.7 Linux SDK and link the maintained full adapter.
# External prerequisites: x86_64 Linux Podman, network for the Ubuntu build
# tools and upstream depends downloads, and the captured archives and params.
# Keep WORK for incremental make; it must not belong to another build.
set -euo pipefail

if [[ $# != 2 || $(uname -sm) != 'Linux x86_64' ]]; then
  printf 'usage (x86_64 Linux): %s WORK CAPTURED_INPUTS\n' "$0" >&2
  exit 2
fi
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
mkdir -p "$1"
work=$(cd "$1" && pwd)
inputs=$(cd "$2" && pwd)
# Focal's glibc supports the unchanged Boost 1.70 and libevent 2.1.8 recipes.
image=docker.io/library/ubuntu@sha256:c664f8f86ed5a386b0a340d981b8f81714e21a8b9c73f658c4bea56aa179d54a

podman run --rm -i --volume "$work:/legacy" --volume "$inputs:/inputs:ro" \
  --volume "$root:/zpoon:ro" --entrypoint /usr/bin/taskset "$image" \
  -c "${LEGACY_BUILD_CPUS:-0-6}" /bin/bash -s <<'BUILD'
set -euxo pipefail
export DEBIAN_FRONTEND=noninteractive CC=gcc CXX=g++ LC_ALL=C TZ=UTC CARGO_BUILD_JOBS=7
# Rootless container IDs need not include the publishers' archive owners.
export TAR_OPTIONS=--no-same-owner
apt-get update
apt-get install -y --no-install-recommends build-essential ca-certificates autoconf automake \
  libtool file wget curl pkg-config python3 git
uname -smr; taskset -pc $$; gcc --version; make --version; ld --version; python3 --version
dpkg-query -W gcc g++ libc6 make autoconf automake libtool
cd /legacy
archive=/inputs/zcash-0512e9eb00f97172346e0fac854625d59771e4f7.tar.gz
sha256sum -c <<<"715b82587097c760fb0d491bfe3e1f4717215ceadabe7598807d44fc9081119f  $archive"
if [[ ! -d src ]]; then
  mkdir src
  tar -xf "$archive" -C src --strip-components=1
fi
mkdir -p downloads log runtime-libs
# The Ubuntu base has libc and libstdc++, but not GCC's OpenMP runtime.
# Keep the exact library from the configured build environment for offline runs.
cp -L /usr/lib/x86_64-linux-gnu/libgomp.so.1 runtime-libs/
for archive in /inputs/boost_1_70_0.tar.bz2 /inputs/libsodium-1.0.15.tar.gz; do
  if [[ -f $archive ]]; then ln -sfn "$archive" downloads/; fi
done
cd src
make -C depends -j7 V=1 HOST=x86_64-pc-linux-gnu BUILD=x86_64-pc-linux-gnu \
  NO_PROTON=1 SOURCES_PATH=/legacy/downloads >/legacy/log/depends.log 2>&1
if [[ ! -f src/Makefile ]]; then
  ./autogen.sh >/legacy/log/autogen.log 2>&1
  CONFIG_SITE="$PWD/depends/x86_64-pc-linux-gnu/share/config.site" \
    ./configure --without-gui --disable-tests --disable-proton \
    --enable-hardening CXXFLAGS=-g >/legacy/log/configure.log 2>&1
fi
make -C src -j7 V=1 zcashd >/legacy/log/zcashd.log 2>&1
# The maintained entry point checks the source archives and all five params.
HISTORICAL_ERA_BUILD=legacy bash /zpoon/scripts/build-historical-eras-adapters.sh \
  /legacy/src - /legacy/out /inputs /inputs >/legacy/log/adapter.log 2>&1
BUILD
