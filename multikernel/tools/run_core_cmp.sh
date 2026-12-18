#!/bin/bash
TOOLCHAIN=leanprover--lean4---v4.35.0 /path/to/orders/multi-kernel-check/tools/multikernel-check.sh /path/to/orders/multi-kernel-check/work/happy-core /path/to/orders/multi-kernel-check/work/happy-core/comparator-O25508675.json /path/to/orders/multi-kernel-check/evidence/comparator/O25508675 9500M 21600
TOOLCHAIN=leanprover--lean4---v4.35.0 /path/to/orders/multi-kernel-check/tools/lean_ro.sh /path/to/orders/multi-kernel-check/work/happy-core /path/to/orders/multi-kernel-check/work/happy-core/AxiomsInventory.lean /path/to/orders/multi-kernel-check/evidence/axioms/axioms-happy-core.log
date -Is > /path/to/orders/multi-kernel-check/evidence/CORE_CMP_DONE
