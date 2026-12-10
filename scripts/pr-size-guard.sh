#!/usr/bin/env bash
# PR size and out-of-scope guard. Requires git; in CI the base branch is given via PR_BASE.
set -euo pipefail

BASE="${PR_BASE:-origin/main}"
MAX_LINES=2000
MAX_FILES=50
MAX_NEW_FILE_LINES=1000
FAIL=0

if git rev-parse --verify "$BASE" >/dev/null 2>&1; then
  RANGE="$BASE...HEAD"
else
  echo "⚠️  base $BASE does not exist, falling back to comparing the working tree"
  RANGE="HEAD"
fi

ADDED=$(git diff --numstat "$RANGE" -- . | awk '{a += $1} END {print a + 0}')
FILES=$(git diff --name-only "$RANGE" -- . | wc -l | tr -d ' ')

echo "== size: +$ADDED lines / $FILES files =="
if [ "$ADDED" -gt "$MAX_LINES" ]; then
  echo "❌ $ADDED added lines exceeds the limit $MAX_LINES"
  FAIL=1
fi
if [ "$FILES" -gt "$MAX_FILES" ]; then
  echo "❌ $FILES changed files exceeds the limit $MAX_FILES"
  FAIL=1
fi

echo "== out-of-scope changes =="
while IFS= read -r f; do
  [ -z "$f" ] && continue
  case "$f" in
    AppliedAnalysis/*) ;;
    AppliedAnalysis.lean) ;;
    *)
      echo "❌ AI must not modify: $f"
      FAIL=1
      ;;
  esac
done < <(git diff --name-only --diff-filter=ACMR "$RANGE" -- .)

echo "== new file line counts =="
while IFS= read -r f; do
  [ -z "$f" ] && continue
  [ -f "$f" ] || continue
  n=$(wc -l < "$f")
  if [ "$n" -gt "$MAX_NEW_FILE_LINES" ]; then
    echo "❌ $f has $n lines, exceeding the new-file limit $MAX_NEW_FILE_LINES"
    FAIL=1
  fi
done < <(git diff --name-only --diff-filter=A "$RANGE" -- .)

if [ "$FAIL" -ne 0 ]; then
  echo "❌ size guard failed"
  exit 1
fi
echo "✅ size guard passed"
