#!/bin/bash
# waits for the serial build's DONE marker (and the core run), then runs after_build.sh through the CPU broker
until [ -f /home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/evidence/build/DONE ]; do sleep 30; done
until [ -f /home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/evidence/CORE_DONE ]; do sleep 30; done
exec /home/openclaw/.local/bin/fleet-run --cpu 1 --seat einstein --order 20261127-einstein-happy-multikernel --name mk-after -- /home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/tools/after_build.sh
