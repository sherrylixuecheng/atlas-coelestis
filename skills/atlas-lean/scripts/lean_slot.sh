#!/bin/zsh
# Use the host admission cap shared by Atlas sessions.
if [[ -n ${HOME:-} ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
helper=${0:A:h}/slot_admission.py
cd "${ATLAS_ROOT:-$PWD}" || exit 2
[[ -f Coelestis.lean && -f lean-toolchain ]] || {
  echo "Run from the Atlas Coelestis root or set ATLAS_ROOT." >&2
  exit 2
}
usage() { echo "expected lean <file.lean>, build <Module...>, or compare[-local] <ID>" >&2; exit 2; }
(( $# >= 2 )) || usage
mode=$1; shift
case $mode in
  lean) [[ $# == 1 && $1 == *.lean && $1 != -* && -f $1 ]] || usage
        cmd=(lake env lean "$@") ;;
  build) for target in "$@"; do
           [[ $target =~ '^[[:alnum:]_]+(\.[[:alnum:]_]+)+$' || $target =~ '^\+[[:alnum:]_]+(\.[[:alnum:]_]+)*$' ]] || usage
         done
         cmd=(lake build "$@") ;;
  compare|compare-local)
         [[ $# == 1 && $1 =~ '^[A-Z]+-[0-9]+(\.[0-9]+)?$' ]] || usage
         cmd=(python3.11 scripts/comparator.py --run)
         [[ $mode == compare-local ]] && cmd+=(--no-sandbox)
         cmd+=("$1") ;;
  *) usage ;;
esac
S=${ATLAS_SLOT_DIR:-/tmp/atlas-slots}
mkdir -p "$S" || exit 2
[[ -w $S && -x $S ]] || { echo "Cannot access $S" >&2; exit 2; }
# Local comparator wrappers may copy this script into a per-task directory.
[[ -f $helper ]] || helper="$PWD/skills/atlas-lean/scripts/slot_admission.py"
while true; do
  slot=$(python3.11 -B "$helper" "$S" "$$") || exit 2
  if [[ -n $slot ]]; then
    trap 'if [[ -f $slot/pid && $(<"$slot/pid") == "$$" ]]; then rm -f "$slot/pid"; rmdir "$slot" 2>/dev/null; fi' EXIT
    trap 'exit 130' INT
    trap 'exit 143' TERM
    "${cmd[@]}"
    exit $?
  fi
  if [[ ${ATLAS_NO_WAIT:-0} == 1 ]]; then
    echo "No Atlas slot available. No command started." >&2
    exit 75
  fi
  sleep 10
done
