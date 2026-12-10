#!/usr/bin/env bash
# Source guard: checks for forbidden constructs, axioms, metaprogramming imports, and file size.
# Usage: bash scripts/source-guard.sh [target directory, default AppliedAnalysis]
set -euo pipefail

TARGET_DIR="${1:-AppliedAnalysis}"
FAIL=0

if [ ! -d "$TARGET_DIR" ]; then
  echo "⚠️  directory $TARGET_DIR does not exist (implementation not started), skipping source check"
  exit 0
fi

echo "== 1/4 forbidden constructs =="
BAD='\b(sorry|admit|native_decide|decide\s*!|unsafe|extern)\b|set_option'
if grep -RInE "$BAD" "$TARGET_DIR" --include='*.lean'; then
  echo "❌ detected forbidden constructs (sorry/admit/native_decide/unsafe/extern/set_option)"
  FAIL=1
else
  echo "✅ no forbidden constructs"
fi

echo "== 2/4 axioms and new constants =="
if grep -RInE '^[[:space:]]*(axiom|constant|opaque)[[:space:]]' "$TARGET_DIR" --include='*.lean'; then
  echo "❌ new axiom/constant/opaque is not allowed"
  FAIL=1
else
  echo "✅ no new axioms or undefined constants"
fi

echo "== 3/4 metaprogramming import boundary =="
if grep -RInE '^[[:space:]]*(meta[[:space:]]+)?import[[:space:]]+(Lean|Lake)\b' \
     "$TARGET_DIR" --include='*.lean'; then
  echo "❌ importing Lean/Lake implementation modules is forbidden (math and metaprogramming must stay separate)"
  FAIL=1
else
  echo "✅ import boundary is clean"
fi

echo "== 4/4 file size =="
while IFS= read -r f; do
  n=$(wc -l < "$f")
  if [ "$n" -gt 1000 ]; then
    echo "❌ $f has $n lines (limit 1000)"
    FAIL=1
  fi
done < <(find "$TARGET_DIR" -name '*.lean' -type f)
[ "$FAIL" -eq 0 ] && echo "✅ per-file line counts OK"

if [ "$FAIL" -ne 0 ]; then
  echo "❌ source guard failed"
  exit 1
fi
echo "✅ source guard passed"
