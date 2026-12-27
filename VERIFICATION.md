# Multi-kernel check of the HaPPY Lean theorems

*This report accompanies version 1.3 of the paper. The check it reports ran on 27 and 28 November 2026 and has not been re-run since. It does not cover the two theorems new in version 1.2; their checks are in the addendum at the end.*

Result of 28 November 2026. **This is a partial result.** All six kernels finished for 17 of the 143 theorems; the other 126 are partial, not passes. No kernel that finished rejected anything. Checks 2, 3 and 4 below are **not met**, and every comparator run was unsandboxed. No re-run of those checks has been done.

**Scope against this repository.** The 143 theorems come from 7 batches of work (table below). 130 of them are declared at the listed file path in this repository's `lean/`; the other 13 (batch A, accepted by 5 of the 6 kernels) are not in it at those paths. **Of the 130 in this repository, 17 (batch C) were accepted by all 6 kernels, 25 (batch B) by 4 of the 6, and 88 (batches D, E, F and G) by 3 of the 6 in the six-kernel run; a separate run with only the default kernel also accepted those 88. So 113 of the 130 are partial, not passes.** This count is by declaration name and path; it does not show that the files are identical to the checked ones.

Below, the findings of the check's own report are given in plain wording. Left out: its retry notes, its theorem list (check 1) and checks 7 and 8, its evidence-pointer lines, and one paragraph about job scheduling on the machine. Of the 34 evidence, tool and challenge paths it names, 20 are in this repository under [`multikernel/`](multikernel/) (its paths are relative to that folder). The other 14 are not, including the full comparator logs, the negative-test folders, the challenge projects and `tools/replay-one.lean` (the one-module replay behind the HappyQEC.Boundary result), though single-file copies of the challenge sources and negative-test outputs are under [`multikernel/evidence/delivery/`](multikernel/evidence/delivery/). The per-theorem verdict tables are in [`multikernel/`](multikernel/).

**Batches.** The 143 theorems come from seven batches of work, named A to G below. File names in [`multikernel/`](multikernel/) carry each batch's internal tag (for example `verdict-O288f7234.tsv` for batch B); the tag is only a file label. The checks ran in two Lean projects of the checking environment: `happy-core` (batch A) and `happy-mk` (batches B to G).

| batch | what it proves | file tag |
|---|---|---|
| A | first prototype, the LeanLab project (not in this repository) | `O25508675` |
| B | the network on QECLean: tiles, network, all contiguous regions | `O288f7234` |
| C | tilings of every radius | `Obf4d88d6_r4` |
| D | boundary state, codespace and stabilizer entropy | `O5b4fd229` |
| E | von Neumann entropy and partial trace | `Oaa67a1c7_r2` |
| F | operator pushing | `O40aeb8dc_a` |
| G | greedy algorithm | `O40aeb8dc_b` |


---

- **Theorems checked:** 143, from the 7 batches A to G.
- **Sandbox disclosure (check 3):** every `lake comparator --paranoid` run here used `--inadvisably-no-sandbox`, because bwrap is not installed on the checking machine and we had no administrator rights to install it. The project's build and export ran unsandboxed as the invoking user, and comparator prints "WARNING: Sandbox disabled, this run is not trustworthy." on each run. What that weakens: a hostile project could tamper with its own build or export. These projects are our own code, not outside input. The flag turns off isolation only; comparator still runs the statement match, the axiom check and the kernels, but by its own warning the run is not a trustworthy defence against a hostile project.
- **Axioms (check 5):** all 143 theorems use at most Lean's standard three (propext, Classical.choice, Quot.sound). Nothing beyond them.
- **Disagreements:** none found. No kernel that finished rejected anything, no statement mismatched, and no extra axiom appeared. The saved logs do contain 8 lines saying a kernel "rejected the solution"; each matches a kill of that kernel by the machine's memory guard, so they are counted as kills, not verdicts (check 6).
- **All six kernels plus statement match:** only **17 of 143** (batch C; unsandboxed run, like all runs here). The other 126 are **partial, not passes**: some kernels did not finish. Most were killed by the memory guard; in the Combined run one was stopped by an outside SIGTERM and one never started (check 6).
  - 13 theorems: 5 of 6 kernels accepted.
  - 25 theorems: 4 of 6 kernels accepted.
  - 88 theorems: 3 of 6 kernels accepted in the six-kernel run; a later, separate run with only the default kernel accepted all 88 as well (kept apart, not added to the 3 of 6)
- So for check 3, the answer the check set out to give ("all agree, or a named disagreement") is only partly in hand: all kernels that finished agree, and the full six-way answer is missing for 126 theorems. **Check 3 is not met.**
- **Separately, module replay (check 4):** leanchecker itself accepted 135 of 136 modules in one project and 3 of 3 in the other. It gave no verdict on the last one (HappyQEC.Boundary), which was accepted only by a one-module copy of leanchecker's replay code. No module was rejected. **Check 4 is not met** (recorded as not met on 28 November 2026; the check's wording is unchanged).
- **What the statement match does not show:** the challenge files were meant to be written from the reports' plain words. In fact the statement text of 125 of the 143 was copied from the checked source signature, and 18 from Lean printed in the report. So the match shows that the checked theorem says what that copied text says; it is not an independent second writing of the statement. The check of meaning is the side-by-side reading in CHALLENGE-FIDELITY.md, done by the same author that wrote the theorems. **Check 2 is not met** (recorded as not met on 28 November 2026; the check's wording is unchanged).

## The check, per batch

| batch | theorems | statement match | axioms | Lean default | Lean paranoid | lean4lean | nanoda | con-leche | con-ron | result |
|---|---|---|---|---|---|---|---|---|---|---|
| A | 13 | 13 match | 13 ok | accept | accept | accept | accept | accept | killed | partial 5/6 |
| B | 25 | 25 match | 25 ok | accept | accept | accept | accept | killed | killed | partial 4/6 |
| C | 17 | 17 match | 17 ok | accept | accept | accept | accept | accept | accept | **pass 6/6** |
| D | 18 | 18 match | 18 ok | not reached | accept | accept | accept | killed | no verdict | partial 3/6 |
| E | 16 | 16 match | 16 ok | not reached | accept | accept | accept | killed | no verdict | partial 3/6 |
| F | 32 | 32 match | 32 ok | not reached | accept | accept | accept | killed | no verdict | partial 3/6 |
| G | 22 | 22 match | 22 ok | not reached | accept | accept | accept | killed | no verdict | partial 3/6 |

Source: `multikernel/tools/mk_verdict.py`, `multikernel/evidence/delivery/comparator-digest.txt`
Where the kernel cells come from: comparator exports all of a batch's theorems, with everything they depend on, into one file, and each kernel checks that whole file. So one kernel's "accepts" covers every theorem of that run. A kill by the memory guard (a watchdog on the checking machine that kills the largest process when the machine runs low on memory) is not a kernel verdict. When the memory guard kills a kernel, comparator still prints "<kernel> kernel rejected the solution", so `tools/mk_verdict.py` reads the memory guard's kill log for the run window and writes KILLED, never REJECT and never PASS.

## Check 2 — challenge files and fidelity (not met)

The files exist for all 143 theorems, but the statement text was not written from the reports' plain words: 125 were copied from the checked source signatures and 18 from Lean printed in the reports.

Six files under `work/happy-mk/Challenge/`, one per batch, and `work/happy-core/Challenge/O25508675.lean` (paths in the checking environment; single-file copies are under `multikernel/evidence/delivery/`) restate each theorem with `sorry` under `HappyChallenge.<batch tag>.<name>`. Each file imports only the modules defining the constants in its statements. CHALLENGE-FIDELITY.md quotes, for each theorem, the report's plain-language line and gives one line on why the Lean statement matches it. Count: `tools/count_bars.py 2` gives theorems 143; complete 143; incomplete 0. A consistency check on 28 November found that CHALLENGE-FIDELITY.md still showed "(challenge not generated yet)" for the 17 batch C theorems: it had been generated before their challenge file and not re-generated. It is re-generated now, and the count also requires each quoted statement to equal the one in the challenge file. The challenge files and comparator runs did not change. Two further limits: the challenge for `HappyQEC.contracted_from_tiles` names a proof term (`_proof_1`) from the checked solution, so it is not self-contained; and some statements are a single named proposition (for example `LegsPartition`), whose meaning lives in the checked definitions, not in the challenge file. (Later we fixed this counting script: its pattern ended a name with a word boundary, which never matches after a trailing `'`, so 3 primed names had been miscounted as missing. The challenge files did not change.)

## Check 3 — comparator --paranoid, six kernels (not met)

All six kernels completed for 17 of 143 theorems; 13 have 5, 25 have 4, 88 have 3. No rejection, no mismatch.

Command (`multikernel/tools/multikernel-check.sh`): `lake comparator --config <batch>.json --paranoid --inadvisably-no-sandbox`, in a cgroup capped at 12 GB, with every output line time-stamped in one comparator.log per run under evidence/comparator/. The four smaller batches D, E, F and G were checked as one run (`Combined`, 88 theorems), split back per batch by `tools/split_combined.py`. Toolchains: batch A (project happy-core) was run on Lean v4.35.0 (comparator log header), the other six batches on v4.36.0-rc2.

Combined history:
- Attempt 1 never reached a kernel. A stale solution file did not build; it is archived in `evidence/comparator/Combined-attempt1`.
- Attempt 2 (22:24 to 03:59): Lean paranoid accepts (00:54:29) and lean4lean accepts, having checked 68,269 declarations (03:02:35). The memory guard then killed nanoda (9,291 MB), con-leche (12,495 MB) and con-ron (12,564 MB) between 03:25 and 03:28, while the machine had 850 to 1,531 MB available. The Lean default kernel started at 03:28:04 and died when the machine restarted at 03:59. Archived in `evidence/comparator/Combined-attempt2` (verdict.tsv was re-made from the saved log; see RC-NOTE.txt).
- Attempt 3: (04:43 to 12:03): Lean paranoid, lean4lean (68,269 declarations) and nanoda accept. The memory guard killed con-leche (11,574 MB) at 12:01:04. con-ron started at 12:01:06 and was stopped with the whole run by a SIGTERM from outside the script at 12:03:24 (exit 143; no memory-guard record; sender not identified), so it has no verdict. The Lean default kernel was not reached. Its log is `evidence/comparator/Combined/comparator.log`.

- Default-kernel-only run (separate, not merged into the six-kernel verdicts): started 13:20 on 11-28; the kernel started at 13:38:06 and accepted at 16:13:37 (rc=0 after 10390 s, peak 7166820 KB). All 88 Combined theorems: statement match, axioms ok, Lean default accept (evidence/delivery/default-only-Combined.tsv). The other five kernels were not run in it (`DEFAULT_ONLY=1 tools/multikernel-check.sh`, same `--inadvisably-no-sandbox` flag).

What the log shows per theorem: comparator prints one "Exporting #[…]" line naming every theorem of the run. It prints a "do not match" or "Illegal axiom" line on the first failure, before any kernel runs, and then one accept/reject line per kernel. There is no separate per-theorem match line: a theorem's "match" and "axioms ok" are inferred from the run reaching its kernels with that theorem named in the run. `verdict.tsv` turns this into one row per theorem with statement, axioms, six kernel cells and a verdict. Count: `tools/count_bars.py 3` counts 7 batches and 143 theorems, all 143 with a verdict row.

Negative: a challenge with one constant changed (Challenge/NegConst.lean: `T513_perfect` with 6 legs changed to 5) is refused, with "Challenge and solution theorem statement do not match: 'HappyChallenge.O288f7234.HappyQEC.Tile.T513_perfect'" (evidence/negative/neg-const).
Negative: a challenge with one inequality changed (Challenge/NegIneq.lean: `paths_le_cut` with `≤` changed to `<`) is refused, with "theorem statement do not match: 'HappyChallenge.O288f7234.HappyQEC.MinCut.paths_le_cut'" (evidence/negative/neg-ineq).
Negative: a solution with an added axiom is refused, with "Illegal axiom detected: 'happy_multikernel_bogus'" (evidence/negative/neg-axiom).

## Check 4 — leanchecker replay of every module (not met)

`tools/leanchecker-replay.sh` runs `LEAN_NUM_THREADS=1 leanchecker -v <module>` per module, saving the command line as the first line of each log.
- happy-core (batch A): 3/3 modules rc=0 (evidence/delivery/leanchecker-happy-core-SUMMARY.txt).
- happy-mk (all other batches): 125 of 126 calls rc=0 (evidence/delivery/leanchecker-happy-mk-SUMMARY.txt). The one failure was the call `leanchecker -v HappyQEC.Boundary`. leanchecker treats a module name as a prefix, so that call covers the parent and its 10 `Boundary.*` submodules in one process. It died with SIGSEGV (rc=139, 35 min, 6.98 GB peak, no memory-guard kill). That is a crash, not a kernel verdict. Follow-up (evidence/delivery/leanchecker-boundary-SUMMARY.txt): each of the 10 submodules was replayed alone through leanchecker, all rc=0. The parent, which the plain call cannot select alone, was replayed through `tools/replay-one.lean`, a verbatim copy of leanchecker's replay restricted to one module: rc=0 (327 s, 6.59 GB peak). replay-one also re-ran Base, Certs and Chunks0 to Chunks3 alone, all rc=0. Chunks4 to Chunks7 were not repeated through replay-one (they already have their own rc=0 leanchecker lines); that duplicate pass was stopped to free memory for the default-kernel run. The Chunks3 log is still named STOPPED-deliberately, but it records that this run finished (OK, exit 0; evidence/delivery/replay-one-Chunks3.log).
- Second try of the crashed call: the same prefix call with an unlimited stack did not accept either (exit 139, evidence/delivery/leanchecker-retry-SUMMARY.txt); a crash is not a kernel rejection. This second try ran at the same time as the default-kernel-only run.
- Single-module mode: `leanchecker --fresh -v HappyQEC.Boundary` (tools/boundary_fresh.sh) selects exactly that one module and replays it together with everything it imports into an empty environment: it ended with exit 124 and did not accept (evidence/delivery/leanchecker-fresh-SUMMARY.txt). 124 is the code `timeout` gives when its limit (7,743 s) fires, and the /usr/bin/time summary inside it is missing too. The file stamps give 7,612 s for the run; that 131 s gap is unexplained. The memory guard records no kill after 12:01 that day. The run printed no rejection, no error and no progress lines, so how far it got is not known (evidence/delivery/leanchecker-fresh.log). Check 4 is short by this one module.
- Total: happy-mk 135 of 136 modules with declarations accepted by leanchecker itself and 1 (the parent HappyQEC.Boundary) only by replay-one, happy-core 3 of 3; 0 rejected. Two index modules (HappyQEC, LeanLab) hold only imports. The plain prefix call crashed twice (above). Count: `tools/count_bars.py 4` gives missing 0, but it counts the replay-one line for the parent; counting leanchecker alone, 1 module is missing.

## Check 5 — axioms

`#print axioms` for all 143 listed theorems: evidence/delivery/axioms-happy-mk.log (130) and axioms-happy-core.log (13). Every line lists a subset of {propext, Classical.choice, Quot.sound} or says "does not depend on any axioms". `tools/count_bars.py 5` gives standard three or fewer 143; problems 0.

## Check 6 — disagreements, kills, partial runs

No kernel rejected anything and no statement mismatched. Every kernel that finished accepted. Each missing kernel cell is one of: a memory-guard kill; one outside SIGTERM (Combined con-ron, sender not identified, no memory-guard record); or a kernel that was never started because the run ended first (Lean default on Combined). These are reported as partial with completed counts:
| run | kernel | what happened | size when stopped | machine memory available |
|---|---|---|---|---|
| A (13 theorems) | con-ron | memory-guard kill, 11-27 15:55:34 | 11,937 MB | 1,389 MB |
| B (25) | con-leche | memory-guard kill, 11-27 19:27:49 | 12,482 MB | 1,366 MB |
| B (25) | con-ron | memory-guard kill, 11-27 19:28:34 | 11,966 MB | 1,432 MB |
| Combined (88), attempt 3 | con-leche | memory-guard kill, 11-28 12:01:04 | 11,574 MB | 1,446 MB |
| Combined (88), attempt 3 | con-ron | outside SIGTERM, 11-28 12:03:24 | not recorded | not recorded |
| Combined (88), attempt 3 | Lean default | never started | | |

Source: `multikernel/verdict-O5b4fd229.tsv`, `multikernel/evidence/delivery/comparator-digest.txt`
In the four split verdict files of the Combined run the con-ron cell reads not-reached. It was started and then stopped (row above); either way it has no verdict. On batch B comparator went on after the two kills and ran the Lean default kernel, which accepted at 19:50:20; the run as a whole ended in an error, and those 25 theorems are reported partial.

Earlier stopped attempts, kept as evidence: batch A attempt 2 (con-leche killed at 9,469 MB while a build ran beside it; the run then ended with exit 143, a SIGTERM, at 12:46:56 while con-ron was running, and there is no record of who sent it) and Combined attempt 2 (nanoda, con-leche, con-ron killed; machine restart). comparator printed "kernel rejected the solution" 8 times across all saved logs. `tools/rejects_vs_kills.py` matches all 8 to a memory-guard kill of that kernel's process within 10 s before the line (evidence/rejects-vs-kills.txt: unmatched 0; the matched memory-guard records are in `multikernel/evidence/delivery/memguard-kills-matched.jsonl`).

About the outside SIGTERM: the restart script runs its steps one after another, so the replay job whose log starts at 12:03:24 started because the comparator had just ended, not beside it. What sent the signal is still not identified.

Other stops that were not kernel verdicts: the Boundary leanchecker SIGSEGV (check 4), and an outside SIGTERM of the Boundary replay on 11-27 22:23 (re-run later).
This check does not fix or work around any of it. How much memory the killed kernels would need to finish is not known. The kills came from the memory guard, which acts when the whole machine runs low on memory (1,366 to 1,446 MB available in the table), with the killed processes in the table at 11,574 to 12,482 MB, near the 12 GB cap of each run; earlier stopped attempts include kills at 9,291 and 9,469 MB. The machine is shared with other work, so a quieter machine might give a different result, though each run's own 12 GB cap would still apply.

Negative: a run killed partway is reported partial with counts, not as a pass. A toy run SIGKILLed after three kernels came out as "PARTIAL(rc=137; kernels completed 3/6)" (evidence/negative/partial-kill-toy/verdict.tsv). The real kills above come out the same way.

---

## Addendum for version 1.2: the every-radius theorem and the tiling theorem

Version 1.2 adds two theorems. They were checked separately from the 143 theorems above.

**`happyRTAllRadii`** ([`lean/HappyQEC/S4/Main.lean:351`](lean/HappyQEC/S4/Main.lean#L351)) proves `HappyRTAllRadii` ([`lean/HappyQEC/Tiling/Statement.lean:86`](lean/HappyQEC/Tiling/Statement.lean#L86)): for every radius r and every contiguous boundary region of the radius-r hexagon patch, the stabilizer entropy of the sign-free boundary group equals the minimum cut. Contiguous regions only; the von Neumann form for every radius is not claimed; the curvature lemma is not used. `Statement.lean` is byte-identical to version 1.1, so its comments, written before the proof, still call the statement "not proved".

- **Six kernels (8 December 2026, in the working project, modules code-identical to those here):** eight statements of the proof, `happyRTAllRadii` among them, were accepted by all six kernels (Lean's default and paranoid modes, lean4lean, nanoda, con-leche and con-ron) through `lake comparator --paranoid`, every statement matching and no extra axiom. Two altered challenges were refused before reaching a kernel ([`evidence/allradii/comparator-verdict.tsv`](evidence/allradii/comparator-verdict.tsv)). Like every run above, this run was unsandboxed (`--inadvisably-no-sandbox`), which the tool flags as not trustworthy against a hostile build.
- **Replay:** `leanchecker` replayed the seven S4 modules, rc = 0 for each ([`evidence/allradii/leanchecker-SUMMARY.txt`](evidence/allradii/leanchecker-SUMMARY.txt)).

**`patch_iso_ball`** ([`lean/HappyQEC/Tiling/T1/Inj.lean:294`](lean/HappyQEC/Tiling/T1/Inj.lean#L294)): for every radius r, the radius-r patch is the radius-r ball of the {6,4} tiling, as planar maps keeping leg order, gluing and boundary. The tiling is the group ⟨a, s | a⁶, s², (sa)⁴⟩ and balls grow by vertex-sharing layers; the identification of that group presentation with the hyperbolic {6,4} tiling is the classical triangle-group correspondence, not re-proved.

- **Six kernels:** not run.
- **Replay (16 December 2026, in the working project, modules code-identical up to import lines):** `leanchecker` replayed the five modules, rc = 0 for each ([`evidence/allradii/leanchecker-tiling-SUMMARY.txt`](evidence/allradii/leanchecker-tiling-SUMMARY.txt)).

**This repository.** The sixteen new modules are ported with no change outside comments except four import lines ([`evidence/allradii/PORT-CHECK.txt`](evidence/allradii/PORT-CHECK.txt)). The whole project was built from an empty build directory with Lake, exit code 0 ([`evidence/allradii/lake-build.log`](evidence/allradii/lake-build.log)), and [`lean/AxiomsAllRadii.lean`](lean/AxiomsAllRadii.lean) prints `propext`, `Classical.choice` and `Quot.sound` for both theorems ([`evidence/allradii/print-axioms-allradii.log`](evidence/allradii/print-axioms-allradii.log)). No `sorry`, `admit`, `native_decide` or `axiom` declaration occurs in the Lean sources ([`evidence/allradii/escape-grep.txt`](evidence/allradii/escape-grep.txt)).

---

## Addendum for version 1.3

Version 1.3 (27 December 2026) changes the presentation of the paper only; no theorem, proposition or definition statement was reworded. No file under `lean/` differs from version 1.2, so no check was re-run for it. The report above and the addendum for version 1.2 stand as written.
