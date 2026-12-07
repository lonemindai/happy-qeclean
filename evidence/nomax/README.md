# evidence/nomax: the curvature lemma NoInteriorMax

- `STATEMENT.md`: the definitions (B_r, Gamma_r, d_r, interior corner) and the claim, exactly the text all five reviewers read (sha256 11b6e1a3..., the hash named in the verdicts).
- `PROOF.md`: the paper proof for every radius, exactly the text the fifth reviewer read (sha256 84b24852...).
- `PROOF-round1.md` ... `PROOF-round4.md`: the earlier revisions, exactly as reviewed in rounds 1-4. Their sha256 values match the hashes named in the verdict headers.
- `REFEREE-ROUND1-VERDICT.txt`, `REFEREE-ROUND2-VERDICT.md` ... `REFEREE-ROUND5-VERDICT.md`: the five verdicts, all "NO GAP". Each reviewer was a fresh sub-session of the same automated system that wrote the proof, told to read only the statement and the proof.

The statement and proof texts are kept byte-identical to what was reviewed, so their internal pointers name files from the original work folder. In this repository:

- `tools/nomax_c.c` is `evidence/code/nomax_c.c`.
- `PRIOR-ART.md` and `growth.tex` (literature notes and an arXiv source used only for cross-checks that the proof does not use) are not included.
- `evidence/instrument/struct_r0-6.jsonl` is `evidence/radius/struct_r0-6.jsonl`.
- "REPORT.md §Bar 4" refers to the original work report, also not included; the counts and commands it gave are in `nomax_runs.jsonl` and `nomax_runs.cmds` here.
- Pointers to other work items (e.g. a ticket's `STATEMENT.md §3` in `STATEMENT.md` line 11) name records outside this repository; they are background, not steps of the proof.

The proof is about the tiling as its statement describes it. That the Lean mosaic `vpatch r` (`lean/HappyQEC/Tiling/Corner.lean`) is that object is an identification outside the proof (minor issue 1 of the round-5 verdict). It is checked only at small radius.
