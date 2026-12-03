#!/usr/bin/env bash
set -euo pipefail

if ! test -x /usr/bin/bwrap; then
  sudo apt-get update
  sudo apt-get install -y bubblewrap
fi
if ! /usr/bin/bwrap --unshare-user --uid 0 --gid 0 --ro-bind / / -- /bin/true; then
  sudo apt-get update
  sudo apt-get install -y apparmor-profiles
  sudo apparmor_parser -r /usr/share/apparmor/extra-profiles/bwrap-userns-restrict
fi
/usr/bin/bwrap --unshare-user --uid 0 --gid 0 --ro-bind / / -- /bin/true
