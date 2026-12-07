# INVENTORY — HaPPY Lean theorems under the six-kernel check

Theorems inventoried: **143**, all covered by the comparator (one challenge each). Verdict tally: PARTIAL 126, PASS 17.
Fingerprint drift between the built copy, the delivered file and the deliver record: **0**.

Commit column: the delivered ticket folders are not tracked in git (`git ls-files` lists none of them),
so each file is pinned by the content fingerprint shared/bin/deliver recorded at delivery (sha256, first
16 hex) and the deliver record name. tools/gen_inventory.py re-hashes the copy the comparator built and
the delivered file and requires both to equal the recorded fingerprint. Exception: the rows marked "not in deliver record (generated file)" (three patch_N_eq_instrument theorems) have no recorded fingerprint; they are pinned only by the built copy and the delivered-folder copy hashing equal.
Orders in scope: 20261125-einstein-25508675, 20261125-einstein-288f7234, 20261125-einstein-5b4fd229,
20261126-einstein-aa67a1c7-r2, 20261126-einstein-bf4d88d6-r4, 20261126-einstein-40aeb8dc-a,
20261126-einstein-40aeb8dc-b (the ledger's delivered HaPPY orders; the ledger sweep is in REPORT.md bar 1).

| # | order | report line | Lean name | file:line | commit (deliver fingerprint) | covered | comparator verdict |
|---|---|---|---|---|---|---|---|
| 1 | 20261125-einstein-25508675 | 50 | `Happy.Perfect.perfectB_iff` | LeanLab/Happy/Perfect.lean:124 | `dfa20bdc9a69e12a` (sub1-pass2-1.json) | yes | PARTIAL(rc=1; kernels completed 5/6; killed: con-ron) |
| 2 | 20261125-einstein-25508675 | 50 | `Happy.Perfect.perfectB_sound` | LeanLab/Happy/Perfect.lean:91 | `dfa20bdc9a69e12a` (sub1-pass2-1.json) | yes | PARTIAL(rc=1; kernels completed 5/6; killed: con-ron) |
| 3 | 20261125-einstein-25508675 | 50 | `Happy.Perfect.perfectB_complete` | LeanLab/Happy/Perfect.lean:114 | `dfa20bdc9a69e12a` (sub1-pass2-1.json) | yes | PARTIAL(rc=1; kernels completed 5/6; killed: con-ron) |
| 4 | 20261125-einstein-25508675 | 53 | `Happy.Perfect.T513_is_stabilizer_state` | LeanLab/Happy/Perfect.lean:154 | `dfa20bdc9a69e12a` (sub1-pass2-1.json) | yes | PARTIAL(rc=1; kernels completed 5/6; killed: con-ron) |
| 5 | 20261125-einstein-25508675 | 54 | `Happy.Perfect.T513_stabilizer_min_weight` | LeanLab/Happy/Perfect.lean:164 | `dfa20bdc9a69e12a` (sub1-pass2-1.json) | yes | PARTIAL(rc=1; kernels completed 5/6; killed: con-ron) |
| 6 | 20261125-einstein-25508675 | 55 | `Happy.Perfect.T513_perfect` (headline) | LeanLab/Happy/Perfect.lean:169 | `dfa20bdc9a69e12a` (sub1-pass2-1.json) | yes | PARTIAL(rc=1; kernels completed 5/6; killed: con-ron) |
| 7 | 20261125-einstein-25508675 | 56 | `Happy.Perfect.Bell3_not_perfect` | LeanLab/Happy/Perfect.lean:177 | `dfa20bdc9a69e12a` (sub1-pass2-1.json) | yes | PARTIAL(rc=1; kernels completed 5/6; killed: con-ron) |
| 8 | 20261125-einstein-25508675 | 70 | `Happy.RT.paths_le_cut` | LeanLab/Happy/RT.lean:150 | `2f50694ae4ce36a9` (sub1-pass2-1.json) | yes | PARTIAL(rc=1; kernels completed 5/6; killed: con-ron) |
| 9 | 20261125-einstein-25508675 | 71 | `Happy.RT.cutCertOK_sound` | LeanLab/Happy/RT.lean:224 | `2f50694ae4ce36a9` (sub1-pass2-1.json) | yes | PARTIAL(rc=1; kernels completed 5/6; killed: con-ron) |
| 10 | 20261125-einstein-25508675 | 72 | `Happy.RT.contracted_complete` | LeanLab/Happy/RT.lean:293 | `2f50694ae4ce36a9` (sub1-pass2-1.json) | yes | PARTIAL(rc=1; kernels completed 5/6; killed: con-ron) |
| 11 | 20261125-einstein-25508675 | 74 | `Happy.RT.entropy_no_truncation` | LeanLab/Happy/RT.lean:426 | `2f50694ae4ce36a9` (sub1-pass2-1.json) | yes | PARTIAL(rc=1; kernels completed 5/6; killed: con-ron) |
| 12 | 20261125-einstein-25508675 | 75 | `Happy.RT.certs_nonempty` | LeanLab/Happy/RT.lean:418 | `2f50694ae4ce36a9` (sub1-pass2-1.json) | yes | PARTIAL(rc=1; kernels completed 5/6; killed: con-ron) |
| 13 | 20261125-einstein-25508675 | 78 | `Happy.RT.rt_all_contiguous` (headline) | LeanLab/Happy/RT.lean:408 | `2f50694ae4ce36a9` (sub1-pass2-1.json) | yes | PARTIAL(rc=1; kernels completed 5/6; killed: con-ron) |
| 14 | 20261125-einstein-288f7234 | 33 | `HappyQEC.Tile.mulVec_opOfMask` | HappyQEC/Tile.lean:137 | `da277b48ae042019` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 15 | 20261125-einstein-288f7234 | 179 | `HappyQEC.rt_all_contiguous` (headline) | HappyQEC/RTAll.lean:61 | `26e208118079dcd7` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 16 | 20261125-einstein-288f7234 | 180 | `HappyQEC.happy_rt` (headline) | HappyQEC/Network.lean:117 | `f352f6f24bfa66af` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 17 | 20261125-einstein-288f7234 | 181 | `HappyQEC.legs_partition` (headline) | HappyQEC/Network.lean:54 | `f352f6f24bfa66af` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 18 | 20261125-einstein-288f7234 | 182 | `HappyQEC.tileRows_layout` (headline) | HappyQEC/Network.lean:86 | `f352f6f24bfa66af` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 19 | 20261125-einstein-288f7234 | 183 | `HappyQEC.contracted_from_tiles` (headline) | HappyQEC/Network.lean:93 | `f352f6f24bfa66af` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 20 | 20261125-einstein-288f7234 | 184 | `HappyQEC.Tile.T513_is_stabilizer_state` (headline) | HappyQEC/Tile.lean:178 | `da277b48ae042019` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 21 | 20261125-einstein-288f7234 | 186 | `HappyQEC.Tile.T513_perfect` (headline) | HappyQEC/Tile.lean:195 | `da277b48ae042019` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 22 | 20261125-einstein-288f7234 | 187 | `HappyQEC.Tile.T513_perfectC` (headline) | HappyQEC/Tile.lean:269 | `da277b48ae042019` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 23 | 20261125-einstein-288f7234 | 188 | `HappyQEC.Tile.tile_matches_fiveQubit` (headline) | HappyQEC/Tile.lean:279 | `da277b48ae042019` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 24 | 20261125-einstein-288f7234 | 189 | `HappyQEC.Tile.tile_code_distance` (headline) | HappyQEC/Tile.lean:297 | `da277b48ae042019` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 25 | 20261125-einstein-288f7234 | 190 | `HappyQEC.Tile.Bell3_not_perfect` (headline) | HappyQEC/Tile.lean:203 | `da277b48ae042019` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 26 | 20261125-einstein-288f7234 | 191 | `HappyQEC.card_regionSet` (headline) | HappyQEC/Entropy.lean:85 | `defe08752cdd09dd` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 27 | 20261125-einstein-288f7234 | 192 | `HappyQEC.card_regionSet_presentation` | HappyQEC/Entropy.lean:128 | `defe08752cdd09dd` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 28 | 20261125-einstein-288f7234 | 193 | `HappyQEC.stabEntropy_presentation` (headline) | HappyQEC/Entropy.lean:147 | `defe08752cdd09dd` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 29 | 20261125-einstein-288f7234 | 194 | `HappyQEC.regionSet_eq_support` (headline) | HappyQEC/Support.lean:19 | `fdbd7f561b7f0d22` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 30 | 20261125-einstein-288f7234 | 194 | `HappyQEC.stabEntropy_eq_support` (headline) | HappyQEC/Support.lean:31 | `fdbd7f561b7f0d22` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 31 | 20261125-einstein-288f7234 | 195 | `HappyQEC.rank_of_certRankB` (headline) | HappyQEC/Rank.lean:163 | `849f4a4167ff7d75` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 32 | 20261125-einstein-288f7234 | 196 | `HappyQEC.stabEntropy_any_phases` (headline) | HappyQEC/Signs.lean:48 | `0df3ff369c85b589` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 33 | 20261125-einstein-288f7234 | 197 | `HappyQEC.stabEntropy_boundary_any_phases` | HappyQEC/Signs.lean:60 | `0df3ff369c85b589` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 34 | 20261125-einstein-288f7234 | 198 | `HappyQEC.stabEntropy_compl` (headline) | HappyQEC/Symmetry.lean:108 | `8af38b625b5e9c60` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 35 | 20261125-einstein-288f7234 | 199 | `HappyQEC.sympImage_lagrangian` | HappyQEC/Symmetry.lean:98 | `8af38b625b5e9c60` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 36 | 20261125-einstein-288f7234 | 200 | `HappyQEC.MinCut.paths_le_cut` (headline) | HappyQEC/MinCut.lean:159 | `1a1e8a2f5dfa203a` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 37 | 20261125-einstein-288f7234 | 201 | `HappyQEC.MinCut.cutCertOK_sound` | HappyQEC/MinCut.lean:233 | `1a1e8a2f5dfa203a` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 38 | 20261125-einstein-288f7234 | 203 | `HappyQEC.regionOK_sound` (headline) | HappyQEC/RT.lean:98 | `51fbb652de297b45` (sub1-pass1-1.json) | yes | PARTIAL(rc=1; kernels completed 4/6; killed: con-leche,con-ron) |
| 39 | 20261125-einstein-5b4fd229 | 28 | `HappyQEC.Boundary.happyGroup_entropy` (headline) | HappyQEC/Boundary.lean:160 | `f233f0d70b35a4d3` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 40 | 20261125-einstein-5b4fd229 | 79 | `HappyQEC.TN.contract_W` (headline) | HappyQEC/TN.lean:189 | `c4f883e8fc7e001a` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 41 | 20261125-einstein-5b4fd229 | 80 | `HappyQEC.TN.contract_fixed` | HappyQEC/TN.lean:199 | `c4f883e8fc7e001a` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 42 | 20261125-einstein-5b4fd229 | 81 | `HappyQEC.HappyState.maskOK_fixes` | HappyQEC/HappyState.lean:194 | `b3a2de6bb2908332` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 43 | 20261125-einstein-5b4fd229 | 82 | `HappyQEC.HappyState.mulVec_opOfMask_all` | HappyQEC/HappyState.lean:135 | `b3a2de6bb2908332` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 44 | 20261125-einstein-5b4fd229 | 83 | `HappyQEC.Boundary.certs` | HappyQEC/Boundary/Certs.lean:146 | `c92cd89e3b8bc8e8` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 45 | 20261125-einstein-5b4fd229 | 84 | `HappyQEC.Boundary.psiH_zero` (headline) | HappyQEC/Boundary.lean:55 | `f233f0d70b35a4d3` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 46 | 20261125-einstein-5b4fd229 | 84 | `HappyQEC.Boundary.vecH_ne_zero` (headline) | HappyQEC/Boundary.lean:61 | `f233f0d70b35a4d3` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 47 | 20261125-einstein-5b4fd229 | 85 | `HappyQEC.Boundary.trueGens_no_neg` | HappyQEC/Boundary.lean:133 | `f233f0d70b35a4d3` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 48 | 20261125-einstein-5b4fd229 | 86 | `HappyQEC.Boundary.happy_rt_contracted` (headline) | HappyQEC/Boundary.lean:169 | `f233f0d70b35a4d3` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 49 | 20261125-einstein-5b4fd229 | 87 | `HappyQEC.finrank_codespace_mul_card` | HappyQEC/Codespace.lean:46 | `5f75f95d6b572cc7` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 50 | 20261125-einstein-5b4fd229 | 88 | `HappyQEC.Pure.card_elems_happyGroup` | HappyQEC/Pure.lean:39 | `cab8226759041a04` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 51 | 20261125-einstein-5b4fd229 | 88 | `HappyQEC.Pure.happy_codespace_dim_one` | HappyQEC/Pure.lean:49 | `cab8226759041a04` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 52 | 20261125-einstein-5b4fd229 | 88 | `HappyQEC.Pure.happy_state_unique` | HappyQEC/Pure.lean:53 | `cab8226759041a04` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 53 | 20261125-einstein-5b4fd229 | 89 | `HappyQEC.Spectral.vnEntropy_eq_stabEntropy` (headline) | HappyQEC/Spectral.lean:97 | `d54e821cef821d02` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 54 | 20261125-einstein-5b4fd229 | 90 | `HappyQEC.Spectral.vnEntropy_of_sq` | HappyQEC/Spectral.lean:52 | `d54e821cef821d02` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 55 | 20261125-einstein-5b4fd229 | 91 | `HappyQEC.Family.rt_one_tile` (headline) | HappyQEC/Family.lean:88 | `5098345797f98a6e` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 56 | 20261125-einstein-5b4fd229 | 91 | `HappyQEC.Family.stabEntropy_one_tile` (headline) | HappyQEC/Family.lean:77 | `5098345797f98a6e` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 57 | 20261126-einstein-aa67a1c7-r2 | 25 | `HappyQEC.PartialTrace.trace_ptrace` | HappyQEC/PartialTrace.lean:72 | `f27fe06b9c9e8d5c` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 58 | 20261126-einstein-aa67a1c7-r2 | 25 | `HappyQEC.PartialTrace.ptrace_isHermitian` | HappyQEC/PartialTrace.lean:84 | `f27fe06b9c9e8d5c` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 59 | 20261126-einstein-aa67a1c7-r2 | 25 | `HappyQEC.PartialTrace.ptrace_add` | HappyQEC/PartialTrace.lean:56 | `f27fe06b9c9e8d5c` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 60 | 20261126-einstein-aa67a1c7-r2 | 25 | `HappyQEC.PartialTrace.ptrace_smul` | HappyQEC/PartialTrace.lean:60 | `f27fe06b9c9e8d5c` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 61 | 20261126-einstein-aa67a1c7-r2 | 25 | `HappyQEC.PartialTrace.ptrace_sum` | HappyQEC/PartialTrace.lean:64 | `f27fe06b9c9e8d5c` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 62 | 20261126-einstein-aa67a1c7-r2 | 26 | `HappyQEC.PartialTrace.ptrace_pauli` | HappyQEC/PartialTrace.lean:173 | `f27fe06b9c9e8d5c` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 63 | 20261126-einstein-aa67a1c7-r2 | 27 | `HappyQEC.PartialTrace.restrict_mul` | HappyQEC/PartialTrace.lean:234 | `f27fe06b9c9e8d5c` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 64 | 20261126-einstein-aa67a1c7-r2 | 28 | `HappyQEC.StabProjector.pureDensity_eq_stabilizerSum` | HappyQEC/StabProjector.lean:54 | `fe003e6e8d34d987` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 65 | 20261126-einstein-aa67a1c7-r2 | 35 | `HappyQEC.VonNeumann.vnEntropy_reducedState` | HappyQEC/VonNeumann.lean:85 | `2aa2fc6ee9a7f2be` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 66 | 20261126-einstein-aa67a1c7-r2 | 36 | `HappyQEC.VonNeumann.vnEntropy_reducedState'` | HappyQEC/VonNeumann.lean:100 | `2aa2fc6ee9a7f2be` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 67 | 20261126-einstein-aa67a1c7-r2 | 37 | `HappyQEC.VonNeumann.ptrace_stabProj` | HappyQEC/VonNeumann.lean:44 | `2aa2fc6ee9a7f2be` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 68 | 20261126-einstein-aa67a1c7-r2 | 37 | `HappyQEC.VonNeumann.regionSum_sq` | HappyQEC/VonNeumann.lean:58 | `2aa2fc6ee9a7f2be` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 69 | 20261126-einstein-aa67a1c7-r2 | 51 | `HappyQEC.HappyVN.happy_rt_vonNeumann` | HappyQEC/HappyVN.lean:27 | `04620e7ab3afa73b` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 70 | 20261126-einstein-aa67a1c7-r2 | 52 | `HappyQEC.HappyVN.happy_rt_vonNeumann_mincut` | HappyQEC/HappyVN.lean:38 | `04620e7ab3afa73b` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 71 | 20261126-einstein-aa67a1c7-r2 | 64 | `HappyQEC.HappyVN.happy_vn_off_by_one` (headline) | HappyQEC/HappyVN.lean:57 | `04620e7ab3afa73b` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 72 | 20261126-einstein-aa67a1c7-r2 | 65 | `HappyQEC.HappyVN.happy_vn_wrong_cut` | HappyQEC/HappyVN.lean:67 | `04620e7ab3afa73b` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 73 | 20261126-einstein-bf4d88d6-r4 | 90 | `HappyQEC.Tiling.happyRTAt_zero` | HappyQEC/Tiling/Statement.lean:101 | `972b4073afccbd71` (sub1-pass1-1.json) | yes | PASS |
| 74 | 20261126-einstein-bf4d88d6-r4 | 164 | `HappyQEC.Tiling.step_counts` (headline) | HappyQEC/Tiling/Patch.lean:189 | `b3ff85d3311aef4e` (sub1-pass1-1.json) | yes | PASS |
| 75 | 20261126-einstein-bf4d88d6-r4 | 165 | `HappyQEC.Tiling.patch_counts` (headline) | HappyQEC/Tiling/Patch.lean:201 | `b3ff85d3311aef4e` (sub1-pass1-1.json) | yes | PASS |
| 76 | 20261126-einstein-bf4d88d6-r4 | 166 | `HappyQEC.Tiling.bLen_rec` (headline) | HappyQEC/Tiling/Patch.lean:217 | `b3ff85d3311aef4e` (sub1-pass1-1.json) | yes | PASS |
| 77 | 20261126-einstein-bf4d88d6-r4 | 166 | `HappyQEC.Tiling.bLen_values` (headline) | HappyQEC/Tiling/Patch.lean:220 | `b3ff85d3311aef4e` (sub1-pass1-1.json) | yes | PASS |
| 78 | 20261126-einstein-bf4d88d6-r4 | 167 | `HappyQEC.Tiling.patch_bnd_k` | HappyQEC/Tiling/Patch.lean:226 | `b3ff85d3311aef4e` (sub1-pass1-1.json) | yes | PASS |
| 79 | 20261126-einstein-bf4d88d6-r4 | 168 | `HappyQEC.Tiling.patch_succ_extends` (headline) | HappyQEC/Tiling/Patch.lean:245 | `b3ff85d3311aef4e` (sub1-pass1-1.json) | yes | PASS |
| 80 | 20261126-einstein-bf4d88d6-r4 | 169 | `HappyQEC.Tiling.legsPartition_all` (headline) | HappyQEC/Tiling/Partition.lean:212 | `fbdb3e3f93c901b0` (sub1-pass1-1.json) | yes | PASS |
| 81 | 20261126-einstein-bf4d88d6-r4 | 169 | `HappyQEC.Tiling.legsPartition_0` (headline) | HappyQEC/Tiling/Patch.lean:269 | `b3ff85d3311aef4e` (sub1-pass1-1.json) | yes | PASS |
| 82 | 20261126-einstein-bf4d88d6-r4 | 170 | `HappyQEC.Tiling.earlierCount_le_three` (headline) | HappyQEC/Tiling/Order.lean:136 | `9e9ac5f1c4f71d52` (sub1-pass1-1.json) | yes | PASS |
| 83 | 20261126-einstein-bf4d88d6-r4 | 170 | `HappyQEC.Tiling.tilesOK_patch` (headline) | HappyQEC/Tiling/Order.lean:84 | `9e9ac5f1c4f71d52` (sub1-pass1-1.json) | yes | PASS |
| 84 | 20261126-einstein-bf4d88d6-r4 | 171 | `HappyQEC.Tiling.patch_1_eq_instrument` (headline) | HappyQEC/Tiling/InstrumentMatch.lean:16 | `09974cca3ff7d849` (sub1-pass1-1.json — not in deliver record (generated file); delivered-folder copy hashes equal) | yes | PASS |
| 85 | 20261126-einstein-bf4d88d6-r4 | 171 | `HappyQEC.Tiling.patch_2_eq_instrument` (headline) | HappyQEC/Tiling/InstrumentMatch.lean:24 | `09974cca3ff7d849` (sub1-pass1-1.json — not in deliver record (generated file); delivered-folder copy hashes equal) | yes | PASS |
| 86 | 20261126-einstein-bf4d88d6-r4 | 171 | `HappyQEC.Tiling.patch_3_eq_instrument` (headline) | HappyQEC/Tiling/InstrumentMatch.lean:32 | `09974cca3ff7d849` (sub1-pass1-1.json — not in deliver record (generated file); delivered-folder copy hashes equal) | yes | PASS |
| 87 | 20261126-einstein-bf4d88d6-r4 | 172 | `HappyQEC.Tiling.patch_one_matches_parent` (headline) | HappyQEC/Tiling/Patch.lean:292 | `b3ff85d3311aef4e` (sub1-pass1-1.json) | yes | PASS |
| 88 | 20261126-einstein-40aeb8dc-a | 91 | `HappyQEC.Pushing.sympOrthogonal_sympImage` | HappyQEC/Pushing.lean:142 | `9275a6d01a46bf25` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 89 | 20261126-einstein-40aeb8dc-a | 92 | `HappyQEC.Pushing.sympOrthogonal_supp` | HappyQEC/Pushing.lean:92 | `9275a6d01a46bf25` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 90 | 20261126-einstein-40aeb8dc-a | 93 | `HappyQEC.Pushing.push_iff_commute` | HappyQEC/Pushing.lean:163 | `9275a6d01a46bf25` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 91 | 20261126-einstein-40aeb8dc-a | 94 | `HappyQEC.Pushing.push_iff_vec` | HappyQEC/Pushing.lean:218 | `9275a6d01a46bf25` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 92 | 20261126-einstein-40aeb8dc-a | 95 | `HappyQEC.Pushing.trivial_iff_allPush` | HappyQEC/Pushing.lean:315 | `9275a6d01a46bf25` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 93 | 20261126-einstein-40aeb8dc-a | 95 | `HappyQEC.Pushing.trivial_iff_stabEntropy` | HappyQEC/Pushing.lean:361 | `9275a6d01a46bf25` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 94 | 20261126-einstein-40aeb8dc-a | 95 | `HappyQEC.Pushing.trivial_iff_reducedState` | HappyQEC/Pushing.lean:423 | `9275a6d01a46bf25` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 95 | 20261126-einstein-40aeb8dc-a | 96 | `HappyQEC.Pushing.perfect_push` (headline) | HappyQEC/Pushing.lean:456 | `9275a6d01a46bf25` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 96 | 20261126-einstein-40aeb8dc-a | 97 | `HappyQEC.Pushing.perfect_iff_reducedState` | HappyQEC/Pushing.lean:501 | `9275a6d01a46bf25` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 97 | 20261126-einstein-40aeb8dc-a | 97 | `HappyQEC.Pushing.perfect_iff_vnEntropy` | HappyQEC/Pushing.lean:509 | `9275a6d01a46bf25` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 98 | 20261126-einstein-40aeb8dc-a | 97 | `HappyQEC.Pushing.perfect_push_unique` | HappyQEC/Pushing.lean:466 | `9275a6d01a46bf25` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 99 | 20261126-einstein-40aeb8dc-a | 97 | `HappyQEC.Pushing.perfect_iff_allPush` | HappyQEC/Pushing.lean:493 | `9275a6d01a46bf25` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 100 | 20261126-einstein-40aeb8dc-a | 98 | `HappyQEC.TilePush.card_elems_tileGroup` | HappyQEC/TilePush.lean:130 | `804b47043853184b` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 101 | 20261126-einstein-40aeb8dc-a | 98 | `HappyQEC.TilePush.vecT513_mem_codespace` | HappyQEC/TilePush.lean:73 | `804b47043853184b` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 102 | 20261126-einstein-40aeb8dc-a | 99 | `HappyQEC.TilePush.tile_perfect` | HappyQEC/TilePush.lean:137 | `804b47043853184b` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 103 | 20261126-einstein-40aeb8dc-a | 100 | `HappyQEC.TilePush.tile_push` (headline) | HappyQEC/TilePush.lean:164 | `804b47043853184b` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 104 | 20261126-einstein-40aeb8dc-a | 100 | `HappyQEC.TilePush.tile_push_unique` (headline) | HappyQEC/TilePush.lean:173 | `804b47043853184b` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 105 | 20261126-einstein-40aeb8dc-a | 100 | `HappyQEC.TilePush.tile_reducedState` (headline) | HappyQEC/TilePush.lean:180 | `804b47043853184b` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 106 | 20261126-einstein-40aeb8dc-a | 100 | `HappyQEC.TilePush.tile_vnEntropy` (headline) | HappyQEC/TilePush.lean:186 | `804b47043853184b` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 107 | 20261126-einstein-40aeb8dc-a | 101 | `HappyQEC.NetPush.net_push_iff` | HappyQEC/NetPush.lean:44 | `937614d15063552a` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 108 | 20261126-einstein-40aeb8dc-a | 101 | `HappyQEC.NetPush.net_push_stab` | HappyQEC/NetPush.lean:50 | `937614d15063552a` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 109 | 20261126-einstein-40aeb8dc-a | 102 | `HappyQEC.NetPush.net_allPush_iff_mincut` | HappyQEC/NetPush.lean:75 | `937614d15063552a` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 110 | 20261126-einstein-40aeb8dc-a | 103 | `HappyQEC.NetPush.net_isometry_iff_mincut` | HappyQEC/NetPush.lean:85 | `937614d15063552a` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 111 | 20261126-einstein-40aeb8dc-a | 104 | `HappyQEC.NetPush.net_isometric_count` | HappyQEC/NetPush.lean:122 | `937614d15063552a` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 112 | 20261126-einstein-40aeb8dc-a | 104 | `HappyQEC.NetPush.net_short_regions` | HappyQEC/NetPush.lean:147 | `937614d15063552a` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 113 | 20261126-einstein-40aeb8dc-a | 104 | `HappyQEC.NetPush.net_long_regions` | HappyQEC/NetPush.lean:157 | `937614d15063552a` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 114 | 20261126-einstein-40aeb8dc-a | 104 | `HappyQEC.NetPush.card_regions` | HappyQEC/NetPush.lean:112 | `937614d15063552a` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 115 | 20261126-einstein-40aeb8dc-a | 105 | `HappyQEC.PushCount.net_push_count` | HappyQEC/PushCount.lean:140 | `bac3ded4c79bcb5a` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 116 | 20261126-einstein-40aeb8dc-a | 106 | `HappyQEC.PushCount.card_pushSpace_mul` | HappyQEC/PushCount.lean:115 | `bac3ded4c79bcb5a` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 117 | 20261126-einstein-40aeb8dc-a | 106 | `HappyQEC.PushCount.pushSpace_eq_map` | HappyQEC/PushCount.lean:63 | `bac3ded4c79bcb5a` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 118 | 20261126-einstein-40aeb8dc-a | 106 | `HappyQEC.PushCount.mem_pushSpace_iff` | HappyQEC/PushCount.lean:103 | `bac3ded4c79bcb5a` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 119 | 20261126-einstein-40aeb8dc-a | 119 | `HappyQEC.NetPush.cutVal_isMinCut` | HappyQEC/NetPush.lean:96 | `937614d15063552a` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 120 | 20261126-einstein-40aeb8dc-b | 52 | `HappyQEC.Greedy.Net.step_wf` (headline) | HappyQEC/Greedy.lean:193 | `4b6c8b24ade6b988` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 121 | 20261126-einstein-40aeb8dc-b | 53 | `HappyQEC.Greedy.Net.greedy_reach` (headline) | HappyQEC/Greedy.lean:245 | `4b6c8b24ade6b988` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 122 | 20261126-einstein-40aeb8dc-b | 53 | `HappyQEC.Greedy.Net.greedy_stuck` (headline) | HappyQEC/Greedy.lean:249 | `4b6c8b24ade6b988` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 123 | 20261126-einstein-40aeb8dc-b | 54 | `HappyQEC.Greedy.Net.stuck_unique` (headline) | HappyQEC/Greedy.lean:295 | `4b6c8b24ade6b988` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 124 | 20261126-einstein-40aeb8dc-b | 54 | `HappyQEC.Greedy.Net.greedy_eq_of_run` (headline) | HappyQEC/Greedy.lean:305 | `4b6c8b24ade6b988` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 125 | 20261126-einstein-40aeb8dc-b | 55 | `HappyQEC.Greedy.Net.greedy_least` | HappyQEC/Greedy.lean:310 | `4b6c8b24ade6b988` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 126 | 20261126-einstein-40aeb8dc-b | 55 | `HappyQEC.Greedy.Net.greedy_closed` | HappyQEC/Greedy.lean:314 | `4b6c8b24ade6b988` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 127 | 20261126-einstein-40aeb8dc-b | 57 | `HappyQEC.Greedy.Net.cut_separates` (headline) | HappyQEC/Greedy.lean:342 | `4b6c8b24ade6b988` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 128 | 20261126-einstein-40aeb8dc-b | 58 | `HappyQEC.Greedy.Net.cutSize_step` (headline) | HappyQEC/Greedy.lean:366 | `4b6c8b24ade6b988` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 129 | 20261126-einstein-40aeb8dc-b | 59 | `HappyQEC.Greedy.Net.greedy_cut_le` | HappyQEC/Greedy.lean:419 | `4b6c8b24ade6b988` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 130 | 20261126-einstein-40aeb8dc-b | 71 | `HappyQEC.GreedyHappy.happyNet_internal'` | HappyQEC/GreedyHappy.lean:41 | `47f72da385127304` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 131 | 20261126-einstein-40aeb8dc-b | 71 | `HappyQEC.GreedyHappy.happyNet_bdy'` | HappyQEC/GreedyHappy.lean:44 | `47f72da385127304` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 132 | 20261126-einstein-40aeb8dc-b | 72 | `HappyQEC.GreedyHappy.cut_eq` | HappyQEC/GreedyHappy.lean:92 | `47f72da385127304` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 133 | 20261126-einstein-40aeb8dc-b | 73 | `HappyQEC.GreedyHappy.greedyOK_sound` | HappyQEC/GreedyHappy.lean:104 | `47f72da385127304` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 134 | 20261126-einstein-40aeb8dc-b | 75 | `HappyQEC.GreedyHappy.greedy_eq_mincut` (headline) | HappyQEC/GreedyAll.lean:73 | `95465596dd69ca92` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 135 | 20261126-einstein-40aeb8dc-b | 76 | `HappyQEC.GreedyHappy.greedy_partition_min` | HappyQEC/GreedyAll.lean:80 | `95465596dd69ca92` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 136 | 20261126-einstein-40aeb8dc-b | 77 | `HappyQEC.GreedyHappy.greedy_any_order` | HappyQEC/GreedyAll.lean:89 | `95465596dd69ca92` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 137 | 20261126-einstein-40aeb8dc-b | 78 | `HappyQEC.GreedyHappy.greedy_entropy` | HappyQEC/GreedyAll.lean:101 | `95465596dd69ca92` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 138 | 20261126-einstein-40aeb8dc-b | 85 | `HappyQEC.GreedyHappy.greedy_rows` | HappyQEC/GreedyAll.lean:67 | `95465596dd69ca92` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 139 | 20261126-einstein-40aeb8dc-b | 99 | `HappyQEC.GreedyHappy.strict_not_mincut` | HappyQEC/GreedyNeg.lean:56 | `ae2243ff85c61d76` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 140 | 20261126-einstein-40aeb8dc-b | 100 | `HappyQEC.GreedyHappy.strict_count` | HappyQEC/GreedyNeg.lean:120 | `ae2243ff85c61d76` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 141 | 20261126-einstein-40aeb8dc-b | 101 | `HappyQEC.GreedyHappy.strictBad_iff` | HappyQEC/GreedyAll.lean:113 | `95465596dd69ca92` (sub1-pass1-1.json) | yes | PARTIAL(rc=143; kernels completed 3/6; killed: con-leche) |
| 142 | 20261126-einstein-bf4d88d6-r4 | 169 | `HappyQEC.Tiling.legsPartition_1` | HappyQEC/Tiling/Patch.lean:270 | `b3ff85d3311aef4e` (sub1-pass1-1.json) | yes | PASS |
| 143 | 20261126-einstein-bf4d88d6-r4 | 169 | `HappyQEC.Tiling.legsPartition_2` | HappyQEC/Tiling/Patch.lean:271 | `b3ff85d3311aef4e` (sub1-pass1-1.json) | yes | PASS |

## Left out (not separately inventoried), with reason

| order | report line | Lean name | file:line | reason |
|---|---|---|---|---|
| 20261125-einstein-25508675 | 77 | Happy.RT.rt_row0 | LeanLab/Happy/RT.lean:317 | one of 42 generated per-start row certificates rt_row0..rt_row41 (report line 77 names the range); assembled into the headline rt_all_contiguous, so checked transitively by every kernel, and replayed by leanchecker |
| 20261125-einstein-25508675 | 77 | Happy.RT.rt_row41 | LeanLab/Happy/RT.lean:358 | same as Happy.RT.rt_row0 |
| 20261125-einstein-5b4fd229 | 28 | HappyQEC.rt_all_contiguous | HappyQEC/RTAll.lean:61 | the 5b4fd229 report cites the parent's theorem (RTAll.lean re-delivered byte-identical); inventoried once, under 20261125-einstein-288f7234 |
| 20261126-einstein-40aeb8dc-b | 74 | HappyQEC.GreedyHappy.g00_01 | HappyQEC/GreedyRows/G00.lean:9 | one of 1722 generated per-region certificates g00_01..g41_41 (report line 74 names the range); assembled into the headline greedy_eq_mincut, so checked transitively by every kernel, and replayed by leanchecker |
| 20261126-einstein-40aeb8dc-b | 74 | HappyQEC.GreedyHappy.g41_41 | HappyQEC/GreedyRows/G41.lean:49 | same as HappyQEC.GreedyHappy.g00_01 |
| 20261126-einstein-40aeb8dc-b | 74 | HappyQEC.GreedyHappy.grow00 | HappyQEC/GreedyRows/G00.lean:51 | one of 42 generated per-row assemblers grow00..grow41 (report line 74); assembled into greedy_rows, so checked transitively, and replayed by leanchecker |
| 20261126-einstein-40aeb8dc-b | 74 | HappyQEC.GreedyHappy.grow41 | HappyQEC/GreedyRows/G41.lean:51 | same as HappyQEC.GreedyHappy.grow00 |

## Ledger sweep (bar 1: any other delivered HaPPY order)

Source: shared/cadre-ops/open-orders.json, einstein orders whose record mentions HaPPY, read when this file was generated.

| order | ledger status | handling |
|---|---|---|
| 20261125-einstein-25508675 | done | in scope; inventoried above |
| 20261125-einstein-288f7234 | done | in scope; inventoried above |
| 20261125-einstein-5b4fd229 | done | in scope; inventoried above |
| 20261125-einstein-happy-paper | delivered | paper draft; 0 Lean files in its folder; no theorem to inventory |
| 20261126-einstein-40aeb8dc-a | done | in scope; inventoried above |
| 20261126-einstein-40aeb8dc-b | done | in scope; inventoried above |
| 20261126-einstein-aa67a1c7 | superseded | superseded; its delivered successor is in scope |
| 20261126-einstein-aa67a1c7-r2 | done | in scope; inventoried above |
| 20261126-einstein-bf4d88d6 | superseded | superseded; its delivered successor is in scope |
| 20261126-einstein-bf4d88d6-r2 | superseded | superseded; its delivered successor is in scope |
| 20261126-einstein-bf4d88d6-r3 | superseded | superseded; its delivered successor is in scope |
| 20261126-einstein-bf4d88d6-r4 | done | in scope; inventoried above |
| 20261127-einstein-happy-s1 | blocked | not delivered; nothing to check |
| 20261127-einstein-happy-s1-r2 | dispatched | not delivered; nothing to check |
| 20261127-einstein-happy-s2 | dispatched | not delivered; nothing to check |
| 20261127-einstein-happy-s2-r2 | dispatched | not delivered; nothing to check |
| 20261127-einstein-wall3-nomax | done | LEFT OUT of this re-run: it was delivered 13:39 on 2026-11-27, after this ticket's run set was frozen, and its own bar 8 already ran this ticket's instrument (same six kernels, `--paranoid --inadvisably-no-sandbox`): verdicts 49 PASS (tickets/20261127-einstein-wall3-nomax/evidence/multikernel/main/verdict.tsv); leanchecker 5/5 of its new modules rc=0 (…/multikernel/leanchecker/SUMMARY). Its inherited modules come from bf4d88d6-r4, replayed here. Its theorems are named one by one in the section "Left out by name" below. |

## Left out by name: 20261127-einstein-wall3-nomax headline theorems

Order 20261127-einstein-wall3-nomax was delivered on 2026-11-27 at 13:39, after this ticket's run set was frozen. None of its theorems is part of this ticket's 143 or of its comparator, axiom or leanchecker runs. Reason for leaving each one out: delivered after the freeze, and checked by that order's own bar 8 with this ticket's instrument (last column, read from its evidence/multikernel/main/verdict.tsv; not re-run here). The list is every theorem of that order named anywhere in its delivered REPORT.md (sha256 8a50e2a4c61ab265), made by tools/wall3_names.py. Paths are relative to that order's folder, lean/. The commit column of the main table is replaced, as there, by the delivery sha256.

| report line | Lean name | file:line | delivery sha256 (file) | covered by this check | that order's own six-kernel row |
|---|---|---|---|---|---|
| 42 | `HappyQEC.Tiling.vpatch_tied` | HappyQEC/Tiling/Corner.lean:512 | 3a82dfd94fe72f7c | no, left out | PASS |
| 44 | `HappyQEC.Tiling.ctrl4_checker_rejects` | HappyQEC/Tiling/NegControlNoMax.lean:49 | b5e9fa267e2f5471 | no, left out | PASS |
| 44 | `HappyQEC.Tiling.ctrl4_not_noInteriorMax` | HappyQEC/Tiling/NegControlNoMax.lean:39 | b5e9fa267e2f5471 | no, left out | PASS |
| 54 | `HappyQEC.Tiling.dist_eq_of_certOK` | HappyQEC/Tiling/NoMax.lean:119 | 163272678863b230 | no, left out | PASS |
| 54 | `HappyQEC.Tiling.noInteriorMax_of_lemmas` | HappyQEC/Tiling/NoMax.lean:82 | 163272678863b230 | no, left out | PASS |
| 54 | `HappyQEC.Tiling.nomaxOK_sound` | HappyQEC/Tiling/NoMax.lean:191 | 163272678863b230 | no, left out | PASS |
| 55 | `HappyQEC.Tiling.noInteriorMax_1` | HappyQEC/Tiling/NoMaxSmall1.lean:63 | 34ebaf6e44686a7f | no, left out | PASS |
| 56 | `HappyQEC.Tiling.hasOpposite_1` | HappyQEC/Tiling/NoMaxLemmas1.lean:169 | 2b5a542e4afd7f10 | no, left out | PASS |
| 56 | `HappyQEC.Tiling.noInteriorMax_1_via_lemmas` | HappyQEC/Tiling/NoMaxLemmas1.lean:173 | 2b5a542e4afd7f10 | no, left out | PASS |
| 56 | `HappyQEC.Tiling.oppNotBothCloser_1` | HappyQEC/Tiling/NoMaxLemmas1.lean:170 | 2b5a542e4afd7f10 | no, left out | PASS |
| 56 | `HappyQEC.Tiling.skelBipartite_1` | HappyQEC/Tiling/NoMaxLemmas1.lean:168 | 2b5a542e4afd7f10 | no, left out | PASS |
| 57 | `HappyQEC.Tiling.certs1bad_differs` | HappyQEC/Tiling/NegControlNoMax.lean:57 | b5e9fa267e2f5471 | no, left out | PASS |
| 57 | `HappyQEC.Tiling.nomaxOK_1_bad` | HappyQEC/Tiling/NegControlNoMax.lean:59 | b5e9fa267e2f5471 | no, left out | PASS |
| 149 | `HappyQEC.Tiling.wc_ge` | HappyQEC/Tiling/Corner.lean:100 | 3a82dfd94fe72f7c | no, left out | PASS |

Names listed: 14. That report's main claim, `NoInteriorMax r` for every r, is proved on paper only (its PROOF.md); there is no Lean theorem of that statement for every r to inventory. The Lean theorem for r = 1 is in the table.
