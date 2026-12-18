#!/bin/bash
# waits for the serial build's DONE marker (and the core run), then runs after_build.sh through the CPU broker
until [ -f /path/to/orders/multi-kernel-check/evidence/build/DONE ]; do sleep 30; done
until [ -f /path/to/orders/multi-kernel-check/evidence/CORE_DONE ]; do sleep 30; done
exec ~/.local/bin/fleet-run --cpu 1 --seat einstein --work item multi-kernel-check --name mk-after -- /path/to/orders/multi-kernel-check/tools/after_build.sh
