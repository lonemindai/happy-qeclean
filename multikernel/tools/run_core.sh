#!/bin/bash
# core work item O25508675 at its delivered pin v4.35.0: comparator (six kernels), then leanchecker replay
export TOOLCHAIN=leanprover--lean4---v4.35.0
/path/to/orders/multi-kernel-check/tools/multikernel-check.sh /path/to/orders/multi-kernel-check/work/happy-core /path/to/orders/multi-kernel-check/work/happy-core/comparator-O25508675.json /path/to/orders/multi-kernel-check/evidence/comparator/O25508675 9500M 21600
printf 'LeanLab.Happy.Perfect\nLeanLab.Happy.Data\nLeanLab.Happy.RT\n' > /path/to/orders/multi-kernel-check/work/replay-core.txt
/path/to/orders/multi-kernel-check/tools/leanchecker-replay.sh /path/to/orders/multi-kernel-check/work/happy-core /path/to/orders/multi-kernel-check/work/replay-core.txt /path/to/orders/multi-kernel-check/evidence/leanchecker-core
date -Is > /path/to/orders/multi-kernel-check/evidence/CORE_DONE
