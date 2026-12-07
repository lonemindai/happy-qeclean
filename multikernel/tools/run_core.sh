#!/bin/bash
# core order 20261125-einstein-25508675 at its delivered pin v4.35.0: comparator (six kernels), then leanchecker replay
export TOOLCHAIN=leanprover--lean4---v4.35.0
/home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/tools/multikernel-check.sh /home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/work/happy-core /home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/work/happy-core/comparator-O25508675.json /home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/evidence/comparator/O25508675 9500M 21600
printf 'LeanLab.Happy.Perfect\nLeanLab.Happy.Data\nLeanLab.Happy.RT\n' > /home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/work/replay-core.txt
/home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/tools/leanchecker-replay.sh /home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/work/happy-core /home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/work/replay-core.txt /home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/evidence/leanchecker-core
date -Is > /home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel/evidence/CORE_DONE
