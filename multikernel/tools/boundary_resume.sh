#!/bin/bash
# boundary_resume.sh : resume the Boundary replay after the 22:23:12 outside stop of its scope
# (SIGTERM, "Terminated"; no memguard record). Waits for mk-combined2 so the two never share memory;
# boundary_replay.sh skips every call already in SUMMARY, so it restarts at replay-one Chunks0.
K=/home/openclaw/.openclaw/workspace-einstein/tickets/20261127-einstein-happy-multikernel
echo "$(date -Is) boundary_resume waiting for mk-combined2" >> $K/evidence/PIPELINE.log
while systemctl --user is-active --quiet mk-combined2; do sleep 60; done
echo "$(date -Is) boundary_resume start" >> $K/evidence/PIPELINE.log
exec $K/tools/boundary_replay.sh
