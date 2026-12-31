#!/bin/sh
# reproduce.sh [OUTDIR] : everything outside Lean. About 5 minutes, two cores. Needs Python 3 and a C++17 compiler (CXX, default c++).
set -eu
case "${1:-}" in "") OUT="" ;; /*) OUT="$1" ;; *) OUT="$PWD/$1" ;; esac
cd "$(dirname "$0")"; [ -n "$OUT" ] || OUT="$PWD/runs"
if [ -e "$OUT" ] && [ -n "$(ls -A "$OUT")" ]; then echo "FAILED: $OUT is not empty"; exit 1; fi
mkdir -p "$OUT"
fail() { echo "FAILED: $*"; exit 1; }
echo "== the 24-letter word, from the definition"
python3 code/check_words.py 123145267314267541327654 | tee "$OUT/word.txt"; grep -q "letters 7 length 24 GOOD" "$OUT/word.txt" || fail word
echo "== compile"
${CXX:-c++} -std=c++17 -O3 -o "$OUT/search" code/search.cpp
${CXX:-c++} -std=c++17 -O3 -o "$OUT/setcover" code/setcover.cpp
echo "== known values r(3..6) = 4, 8, 12, 17 with both programs"
while read -r n L c; do
  a=$("$OUT/search" $n $L | sed -n 's/^RESULT.* classes //p'); b=$("$OUT/setcover" rec $n $L v | sed -n 's/^RESULT.* classes \([0-9]*\).*/\1/p')
  echo "n=$n L=$L classes $a $b"; [ "$a" = "$c" ] && [ "$b" = "$c" ] || fail "n=$n L=$L"
done <<'EOF'
3 3 0
3 4 1
4 7 0
4 8 10
5 11 0
5 12 17
6 16 0
6 17 24
EOF
echo "== plain brute force for small cases"
"$OUT/setcover" brute 4 11 > "$OUT/brute_4_11.log"; "$OUT/setcover" brute 5 12 > "$OUT/brute_5_12.log"
grep -h BRUTE "$OUT"/brute_*.log
grep -q "classes=2745$" "$OUT/brute_4_11.log" && grep -q "classes=17$" "$OUT/brute_5_12.log" || fail "brute force"
echo "== can the set-cover search find a word that exists?"
"$OUT/setcover" ext 123145267314267541327654 | tee "$OUT/ext.txt"; grep -q "YES" "$OUT/ext.txt" || fail ext
echo "== 7 letters, length 23 (search.cpp in two parts)"
"$OUT/search" 7 23 0 2 > "$OUT/search_7_23_part0.log" & a=$!
"$OUT/search" 7 23 1 2 > "$OUT/search_7_23_part1.log" & b=$!
wait $a; wait $b
grep -h RESULT "$OUT"/search_7_23_part?.log
[ "$(grep -c '^RESULT.* classes 0$' "$OUT/search_7_23_part0.log")" = 1 ] && [ "$(grep -c '^RESULT.* classes 0$' "$OUT/search_7_23_part1.log")" = 1 ] || fail "search 7 23"
echo "== 7 letters, length 23 (setcover.cpp)"
"$OUT/setcover" rec 7 23 > "$OUT/setcover_7_23.log"; grep RESULT "$OUT/setcover_7_23.log"
grep -q '^RESULT n=7 L=23 classes 0 ' "$OUT/setcover_7_23.log" || fail "setcover 7 23"
echo "== the numbers of classes at all intermediate stages agree"
counts() { sed -n 's/^\(n=[2-6] L=[0-9]* max<=[0-9]* classes=[0-9]*\).*/\1/p' "$1" | sort; }
counts "$OUT/search_7_23_part0.log" > "$OUT/c0"; counts "$OUT/search_7_23_part1.log" > "$OUT/c1"; counts "$OUT/setcover_7_23.log" > "$OUT/c2"
cmp "$OUT/c0" "$OUT/c1" && cmp "$OUT/c0" "$OUT/c2" || fail "stage counts"
echo "$(wc -l < "$OUT/c0" | tr -d ' ') stages, identical"
echo "REPRODUCED"
