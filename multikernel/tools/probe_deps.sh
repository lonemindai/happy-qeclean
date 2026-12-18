#!/bin/bash
/path/to/orders/multi-kernel-check/tools/lean_ro.sh /path/to/work/happy-greedy /path/to/orders/multi-kernel-check/work/draft/Deps_greedy.lean /path/to/orders/multi-kernel-check/work/draft/Deps_greedy.log
/path/to/orders/multi-kernel-check/tools/lean_ro.sh /path/to/work/happy-push /path/to/orders/multi-kernel-check/work/draft/Deps_push.lean /path/to/orders/multi-kernel-check/work/draft/Deps_push.log
date -Is > /path/to/orders/multi-kernel-check/work/draft/PROBE_DONE
