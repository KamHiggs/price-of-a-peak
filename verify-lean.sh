#!/bin/sh
set -eu
cd "$(dirname "$0")"
L=${LEAN:-lean}
case "$L" in /*) ;; *) L=$(command -v "$L") ;; esac
"$L" --version | grep -F 'version 4.24.0,'
work=$(mktemp -d)
trap 'rm -f "$work"/*.lean "$work"/*.olean "$work"/out; rmdir "$work"' EXIT
cp proof/*.lean "$work/"
cd "$work"
export LEAN_PATH="$work"
unset LEAN_SRC_PATH LEAN_PATH_EXTRA
if grep -E '(^|[^[:alnum:]_])(axiom|sorry|admit|unsafe|native_decide|implemented_by|extern|partial|run_tac)([^[:alnum:]_]|$)' *.lean ; then exit 1; fi
for f in Tropical Sharp Cover Depth Adaptive Known Capacity Repair Grid Protocol; do
  "$L" -DwarningAsError=true -o "$f.olean" "$f.lean" >out || { cat out; exit 1; }
  cat out
  if grep -Ev "^'.*' (does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" out; then exit 1; fi
  grep -q 'axioms' out
done
echo PASS
