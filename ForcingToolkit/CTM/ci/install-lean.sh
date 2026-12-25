#!/usr/bin/env bash
# Ubuntu x86_64. Official Lean release, checksum pinned (from the release asset digest).
set -euo pipefail
version=4.37.0-rc1
test "$(cat lean-toolchain)" = "leanprover/lean4:v$version"
archive="lean-$version-linux.tar.zst"
cd "$RUNNER_TEMP"
curl --fail --location --silent --show-error --retry 5 --retry-all-errors --max-time 450 \
  -o "$archive" "https://github.com/leanprover/lean4/releases/download/v$version/$archive"
echo "2e1bbb832870bb81b7131cb70b13aec2cc7ed9f22e2bdbb236b86076ae20382d  $archive" | sha256sum --check
mkdir toolchain
tar --zstd -xf "$archive" --strip-components=1 -C toolchain
rm "$archive"
"$RUNNER_TEMP/toolchain/bin/lean" --version
echo "$RUNNER_TEMP/toolchain/bin" >> "$GITHUB_PATH"
