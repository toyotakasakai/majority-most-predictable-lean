#!/usr/bin/env bash
# usage: ./check.sh            full inspection; prints PASS or FAIL, exit code 0 only on PASS
#        ./check.sh approve    freeze Paper/Statements.lean, ONLY after the author has approved it
set -uo pipefail
cd "$(dirname "$0")"; S=Paper/Statements.lean
if [ "${1:-}" = approve ]; then sha256sum $S results.txt > approved.sha256; cat approved.sha256; exit; fi
bad=0; fail(){ echo "FAIL: $*"; bad=1; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
[ -f approved.sha256 ] && sha256sum -c --quiet approved.sha256 || fail "statements differ from the approved ones, or were never approved"
grep -hE '^import' $S | grep -vE '^import Mathlib(\.|$)' && fail "Statements.lean may import Mathlib only"
lake build >"$tmp/build" 2>&1 || { tail -40 "$tmp/build"; fail "build"; echo "RESULT: FAIL"; exit 1; }
{ echo "import Paper"; echo "open Paper"
  grep -vE '^\s*(#|$)' results.txt | while read -r st pf; do
    echo "example : Paper.$st := Paper.$pf"; echo "#print axioms Paper.$pf"; done; } > "$tmp/C.lean"
n=$(grep -c '^example' "$tmp/C.lean"); [ "$n" -gt 0 ] || fail "results.txt lists nothing"
lake env lean "$tmp/C.lean" >"$tmp/out" 2>&1 || { cat "$tmp/out"; fail "a proof does not prove its approved statement"; }
tr '\n' ' ' <"$tmp/out" | grep -oE "'[^']+' (does not depend on any axioms|depends on axioms: \[[^]]*\])" | tee "$tmp/ax"
[ "$(wc -l <"$tmp/ax")" = "$n" ] || fail "axioms not reported for every result"
grep -oE '\[[^]]*\]' "$tmp/ax" | tr -d '[] ' | tr ',' '\n' | grep -vxE 'propext|Classical\.choice|Quot\.sound|' | sort -u >"$tmp/extra"
[ -s "$tmp/extra" ] && fail "forbidden axioms: $(tr '\n' ' ' <"$tmp/extra")"
# second, independent checker (nanoda, written in Rust): rechecks the listed proofs and all they use
if [ $bad = 0 ]; then
  grep -vE '^\s*(#|$)' results.txt | awk '{print "Paper."$2}' >"$tmp/names"
  lake env leanexport Paper -- $(cat "$tmp/names") >"$tmp/export" 2>"$tmp/err" || { tail "$tmp/err"; fail "export"; }
  echo "{\"export_file_path\":\"$tmp/export\",\"permitted_axioms\":[\"propext\",\"Classical.choice\",\"Quot.sound\"],\"unpermitted_axiom_hard_error\":true,\"nat_extension\":true,\"string_extension\":true,\"num_threads\":2}" >"$tmp/n.json"
  nanoda_bin "$tmp/n.json" >"$tmp/nan" 2>&1 && { echo "second checker: ok"; tail -3 "$tmp/nan"; } || { tail -15 "$tmp/nan"; fail "second checker"; }
fi
[ $bad = 0 ] && echo "RESULT: PASS ($n results)" || { echo "RESULT: FAIL"; exit 1; }
