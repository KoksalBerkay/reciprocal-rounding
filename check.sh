#!/bin/sh
set -eu
cd -- "$(dirname -- "$0")"
LEAN=${LEAN:-lean}
CXX=${CXX:-c++}
"$LEAN" --version
"$LEAN" -DwarningAsError=true -t 0 ReciprocalRounding.lean
# Use a private temporary directory inside the extracted package.
tmp=$(mktemp -d ./.rr-check-XXXXXX)
trap 'rm -rf -- "$tmp"' EXIT HUP INT TERM
"$CXX" -std=c++17 -O3 -Wall -Wextra -Werror scan.cpp -o "$tmp/scan"
"$tmp/scan" 12 brute
test "$("$tmp/scan" 13 | tee "$tmp/p13" | sed 's/^.*safe numerators: //')" = "4096 4411 4551 4915"
"$tmp/scan" 24 full > "$tmp/p24"
test "$(sed -n 's/^.*safe numerators: //p' "$tmp/p24")" = "8388608 9831833 9925993 10437559 10610063 11230937 11686455"
grep -Fxq 'total mismatches: 19061267818306' "$tmp/p24"
cat "$tmp/p13" "$tmp/p24"
