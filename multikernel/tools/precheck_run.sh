#!/bin/bash
for c in O288f7234 O5b4fd229 Oaa67a1c7_r2 O40aeb8dc_b; do /path/to/orders/multi-kernel-check/tools/lean_ro.sh /path/to/work/happy-greedy /path/to/orders/multi-kernel-check/work/draft/Pre_$c.lean /path/to/orders/multi-kernel-check/work/draft/Pre_$c.log; done
/path/to/orders/multi-kernel-check/tools/lean_ro.sh /path/to/work/happy-push /path/to/orders/multi-kernel-check/work/draft/Pre_O40aeb8dc_a.lean /path/to/orders/multi-kernel-check/work/draft/Pre_O40aeb8dc_a.log
date -Is > /path/to/orders/multi-kernel-check/work/draft/PRE_DONE
