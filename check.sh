#!/bin/sh
# Enter each package before invoking Elan so it selects the pinned toolchain.
set -eu
cd "$(dirname "$0")"
case "$*" in
  ""|--replay) ;;
  *) echo "Usage: ./check.sh [--replay]" >&2; exit 2 ;;
esac

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-5}"
lake --wfail build
(cd general && lake --wfail build)

if [ "${1-}" = --replay ]; then
  lake env leanchecker -v MajorityBounds MajorityLower MajorityLowerChecks ExplicitMajority ExplicitMajorityChecks
  (cd general && lake env leanchecker -v GeneralMajority GeneralMajorityChecks Majority Shared)
fi
