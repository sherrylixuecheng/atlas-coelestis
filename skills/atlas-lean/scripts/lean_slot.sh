#!/bin/zsh
# Share five job slots with other Atlas sessions. Never default to a full build.
if [[ -n ${HOME:-} ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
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
S=${ATLAS_SLOT_DIR:-$HOME/.cache/atlas-coelestis/lean-slots}
mkdir -p "$S" || exit 2
[[ -w $S && -x $S ]] || { echo "Cannot access $S" >&2; exit 2; }
# A slot is a directory holding its owner's PID. A slot whose recorded process
# no longer exists (killed hard, machine rebooted) is reclaimed. A slot without
# a PID file is never touched: it is being created, or an older runner owns it.
reclaim() {
  local slot=$1 pid stale
  [[ -f $slot/pid ]] || return 0
  pid=$(<"$slot/pid")
  [[ $pid == <-> ]] || return 0
  ps -p "$pid" >/dev/null 2>&1 && return 0
  stale="$slot.stale.$$"
  mv "$slot" "$stale" 2>/dev/null || return 0
  if [[ -f $stale/pid && $(<"$stale/pid") == "$pid" ]]; then
    rm -f "$stale/pid" && rmdir "$stale"
    echo "Reclaimed $slot from exited process $pid" >&2
  else
    mv "$stale" "$slot" 2>/dev/null
  fi
  return 0
}
while true; do
  for i in 1 2 3 4 5; do
    slot="$S/slot$i"
    [[ -d $slot ]] && reclaim "$slot"
    if mkdir "$slot" 2>/dev/null; then
      print -r -- $$ > "$slot/pid"
      trap 'rm -f "$slot/pid"; rmdir "$slot" 2>/dev/null' EXIT
      trap 'exit 130' INT
      trap 'exit 143' TERM
      "${cmd[@]}"
      exit $?
    elif [[ -e $slot && ! -d $slot ]]; then
      echo "Cannot acquire $slot" >&2
      exit 2
    fi
  done
  if [[ ${ATLAS_NO_WAIT:-0} == 1 ]]; then
    echo "No Atlas slot available. No command started." >&2
    exit 75
  fi
  sleep 10
done
