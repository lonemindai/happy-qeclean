# Placeholder scrub of evidence and tool files (version 1.2)

Before version 1.2 was published, the 69 files below were edited to replace host paths and internal work-item identifiers with neutral placeholders, for example `/path/to/orders/<name>`, `/path/to/work/`, `~/.elan`, `order <name>`, and machine scratch and control-group paths as `<scratch-file>`, `<scratch-dir>` and `<cgroup>`. Nothing else in them changed. No file under `lean/` (the built project), no `.tex` file and no figure was edited by this scrub; the seven challenge copies `multikernel/evidence/delivery/Challenge-*.lean` are evidence copies outside the build, and only their first comment line changed.

Each file's earlier text is byte-identical to the same path at tag `v1.1` (commit `b664cc69`), so hashes recorded inside the evidence, such as the referee verdicts in `evidence/nomax/`, can be checked against that tag. Hashes below are sha256.

| file | before (tag v1.1) | after (this version) |
|---|---|---|
| `evidence/axioms/axioms-happy-core.log` | `e8eaf95e608b01e8ed47bbf9ea6b06aff512a3268e73d93e997135d78065c95c` | `48cdebb269863fd5073128669d42e6ce71aa5d22f197254b32631660625e108d` |
| `evidence/axioms/axioms-happy-mk.log` | `214ae32edc51ae86c14f77589ee8adf0f338498b10210a4fcf5695f119bffeef` | `6c115800f7a713b5f05f99021a3f5c5b76c29a8120d5f23cdab3a81644aa8c86` |
| `evidence/code/gf2_intervals.c` | `c2ce8c54a2de17a8192e0868900f57a40d4aae24d2f6f4dbff7e29b11fac79e6` | `f234ca709e442e8c5e22e954d01a7dee10a21b66cfe0be7d7a39dc8fbfcc6628` |
| `evidence/code/nomax_c.c` | `ac740f91d0537bc30f1169cc6035f179288730dfc2f50f30e8b19e3834910272` | `50dee819b67e9db805ed370585a7a9b9901cf4e54eb8df33107cb197e00058f0` |
| `evidence/code/peel.py` | `de3f8ea83c355667fd9e90a0fb066920cd48e88524eb6ab25b0db7de0d14a0b4` | `b580b486041780964533e55641dc655451c4847b5607b6ecd485169e3b007fd1` |
| `evidence/code/wall3_rt.py` | `c6c7cc7f69d784c9234697e0f4fda4793ea59b41feacd30bc279d177bf41ad23` | `ff5569ccd8691cd1ca6569951ffcfcb36c41985f0faf6146c5021b5e661d7e8a` |
| `evidence/nomax/PROOF-round1.md` | `86690eac8eb6eec267f0b6f59f42876d11278b75bff2a3e777e29605ffb63d36` | `59ae39e29a893fe8b3bcb28a58f6b79fbdd4083bffb9da0c6f0238459cebe16f` |
| `evidence/nomax/PROOF-round2.md` | `69e2cde77cd44df069bb8d10d0b6c704b1af2813556168db7e7fb427e1aa3a2b` | `bedeff03478e38cf2e0cd91f770e3e59c9005c09dedd413aca0cd00604fc9cd9` |
| `evidence/nomax/PROOF-round3.md` | `5d4600e3fb5b61308a0b0f269057384986fe0f343fcb55326282c721868fc65d` | `b692d52173102a984b86cc2cf0c15a4239e6a1775ecf7a6fe0367d5eae294f65` |
| `evidence/nomax/PROOF-round4.md` | `4b433a4746b413b47640a13dd53bce49acb54162cff3e39aa05eaf6903a9bb47` | `afaba5b216f4471f9399d39f96e107e1e61b66fe59ad38e449cc3f3f582d9b6a` |
| `evidence/nomax/PROOF.md` | `84b2485265a63e341a1f1eb17020299ca628855c39c6eb75d2cc483cb25c896d` | `5eec460ec071b4bf3c6a008ce12a0c344e656e3aebe87ba0fa95f0dff37bc3d7` |
| `evidence/nomax/REFEREE-ROUND3-VERDICT.md` | `028f55d63acfceea4d19ddb98d28efd0d500aa7aae0a6f0938c0e21a478105cd` | `b06c3dc8bea3bb8b52af4182e6d0dcb5f7b6b4a7878930a893fd2a7974acc081` |
| `evidence/nomax/REFEREE-ROUND4-VERDICT.md` | `a000bb1f468009a85bddab84132d916f9a39e29e88ad514992f4f7d765bd9a32` | `86854d8f553437dd66aab21f21c6b5ec5ab9544f1ee865f973fbbf03fce6886b` |
| `evidence/nomax/STATEMENT.md` | `11b6e1a3928611d8b00740cbc431c02152479e71092b4a620b9e14be8f3ee77e` | `1cab2997e90e49bb6c6afd7c84b42ea1e7bd21a98547031535e3b31e28eb3910` |
| `evidence/nomax/comparator-six-kernels.log` | `19a6fb30d6aed73153b14b9374a977a00ce6cf47a91d6ef162ef1706d6fa4325` | `58175eddb966d4e25e9ac5fa66de1f8f8ad9930d1d8c7c85ca7657c6c7dd969a` |
| `evidence/vn/AxiomsVN.log` | `e0db614ebaf8d213d5c9c345036093f6460320ec1a94f8166938696a1e4b7c92` | `1c8acbe224fe1d33aed7cd5f364841d7b2ee2a88e799c802f1c95047211054af` |
| `evidence/vn/NegControlFail.log` | `97b89595b78a2e943f058fa239892ef11b54488109495a39edbee62b70a9dc62` | `7551d6cded6c3cd63df8fbb5d91d8ad646251a95dfd74e7995954bde2c00b99c` |
| `evidence/vn/NegControlPass.log` | `7d2d8d7870f0619c644c3b9b6a3fc0c6bfa3430c7d698cb3101b26f6293cc52c` | `42a0f3d31c6763bbddc8a8be7dc85c5e454e4e695c06237a32c193561c120fd4` |
| `evidence/vn/RegionsVN.log` | `a15dd1c3aa09869e72640cb0849064fc37bc0a14727cdd12fa91684cb298d86b` | `12580496edbb3839cef153f0f67107894b475e7f2034e905ff2d6c9163eb2b23` |
| `multikernel/CHALLENGE-FIDELITY.md` | `b931cda3bb39e10496a1da9efea6c86a20ed9e6d39aea4f91954faf031029f71` | `c3ea94104c466c3e267d9eeed8b90e8dbc3611bd357dcbdde7a048ac5008dd5d` |
| `multikernel/INVENTORY.md` | `f8a2057307f9cc906f0c6dda427032cc58841c18faa7b3bb51d67c84a16d6148` | `98c44436d0cbc3cc0b7b38fa11a877b113c22cb26d818af10b23f51749cdc2f5` |
| `multikernel/REPORT.md` | `6b842e49bb53d36d5e71e39629ea79ad10f60caca3468f0c643b85b9f2f2a115` | `444e1149306d86a846f7342fa2a9bdb327346a7575ae4d47f17ecc2cfeef2ee7` |
| `multikernel/evidence/delivery/Challenge-O25508675.lean` | `1a1f5a4788a37fbc76ce69937fc469087e3199e6e419a254097901574297b8ad` | `f66e45f8468627775e6d94bee327ca2e356417604fd4b873ba6362f52599ca66` |
| `multikernel/evidence/delivery/Challenge-O288f7234.lean` | `901a3ce90348ed48b161513ebd7e3fab42a2a7c7b15b79f76d5242eff9db7561` | `1477f231d2dbb4965a80875988eae665ebb0a958a8c97a3686c55c732f8108dc` |
| `multikernel/evidence/delivery/Challenge-O40aeb8dc_a.lean` | `d9b49507c738f2942ba7973a0a71d912b8f79eaddd6a49f08f583a0a9e86148f` | `4052c443bcee2504d343756b4eb8d8ae5f8ceea957b871337cf557486257ae4f` |
| `multikernel/evidence/delivery/Challenge-O40aeb8dc_b.lean` | `86e4847916b5f309df3fb8f76343450df902153a232d24a5204d1828773d11d6` | `359e846259899dcf94dfe4309d65a20ce03456479cb87b6ef1303f4da098d7c2` |
| `multikernel/evidence/delivery/Challenge-O5b4fd229.lean` | `21e4fefaec0f2b06f95ce9c87ca6ed74eda2c9fae865e47c60740c3e32019567` | `9da98e251aedc841d6aa325a32513f0170bc7f67f8caa4ab86a3846882cf20b1` |
| `multikernel/evidence/delivery/Challenge-Oaa67a1c7_r2.lean` | `5cd9000f6a10cad76da1cadf1128b0907ac5760697e3d0f7afe65bf88c2eb978` | `59b7380316ccbf1471f8b2c03f21b13d4265137f2d7316aa74bdc97f941f7cca` |
| `multikernel/evidence/delivery/Challenge-Obf4d88d6_r4.lean` | `5f601fba37e91f8b2814f68d3a84beb0fd7fa301e6f07247bd567437146447a7` | `8b04f9f620f29d4fe29b391799624f27003251f3d4b6d11716279f131c6e3796` |
| `multikernel/evidence/delivery/LESSONS-excerpt.md` | `409ae3cf388ef21db79b9b51a032c5327abc9d1a170a5bd9f615935a56ad730c` | `a1aca58fc4b31bdd51860028aeff88773531c4407658b05d0990820e7ec2f7cb` |
| `multikernel/evidence/delivery/axioms-happy-core.log` | `e8eaf95e608b01e8ed47bbf9ea6b06aff512a3268e73d93e997135d78065c95c` | `48cdebb269863fd5073128669d42e6ce71aa5d22f197254b32631660625e108d` |
| `multikernel/evidence/delivery/axioms-happy-mk.log` | `214ae32edc51ae86c14f77589ee8adf0f338498b10210a4fcf5695f119bffeef` | `6c115800f7a713b5f05f99021a3f5c5b76c29a8120d5f23cdab3a81644aa8c86` |
| `multikernel/evidence/delivery/comparator-digest.txt` | `3f07166288a16e389129370f1c4c73b1d15b05a1bebda825c6fbb18c00f70153` | `af4da23827e1d9d9e90de4668684ae57a1d800c77cb344770cf1008b21a8aaed` |
| `multikernel/evidence/delivery/host-notes.md` | `cf79d6b4839d11c8c315d10dff8f5ec73bdb480f4d80f201bd3392910bb19092` | `da6b0110e41e030654fc2f3e94dddb001b5096b2f1bccb1cc5db66869639241c` |
| `multikernel/evidence/delivery/leanchecker-fresh.log` | `08a243614bf6976d25bcc669f5345daa33b3939fb4da535599acecfcb2c7e2f2` | `e40a39d97c053d66b1070bb024cbf434c617163cbd345c037cda929981f427f2` |
| `multikernel/evidence/delivery/memguard-kills-matched.jsonl` | `838202fa2c4882b4ef51a642ce51036b3fe2466431dea335d139457ceab917a6` | `64c667420a6ffbf8e0934dd7c75c5bd3e976a42ce1f5f0f6e570d8c3467c397e` |
| `multikernel/evidence/delivery/negative-bar1.txt` | `8d91a5ba0e5a653609d61a7f61a7cf6031f830edbc2f500e472850de4f5bd9f6` | `5b7c3558bdfbdc52c33c4079206935881423f496ccd9ac9a575a8971bb966061` |
| `multikernel/evidence/delivery/replay-one-Chunks3.log` | `37ecd9cac64261e150967d90e08abb1369230c8276719b123c88a35167a990b3` | `473295d5d0fd72ea77909b0b29cb27e6d7fbdc118d605a6ce333ba4d5a4f24b4` |
| `multikernel/tools/after_build.sh` | `25f16f90b70a4f135ef25f9a96efad8e4ac97d84a858574513e2facb62edfd16` | `8f344e50af1077441f8f3db140382f7d5c069634dd0e8883ec97a4d89f8bcbbe` |
| `multikernel/tools/apply_bar4_annotation.py` | `2ad02fae370b3c0bd3d3cfbda3704d508378d81e23926c2b10fa910a0037dabf` | `dc487ddf617c708ce81127ee6ea369e24cd26ef8e626691cf8884af2efb6d769` |
| `multikernel/tools/blind_audit.py` | `cf22bebec82a3985195eee54441e75fb7dc295a329ff9a22d3648398bdae8fda` | `a5635759e7575e0590dbe3e440b59657b77d06a94a2b3cf0d0dcab11e0adda54` |
| `multikernel/tools/blind_bundle.py` | `20528bb701550f156f30b9b3de3b37fb9e83398659734b727d69169fb21bb292` | `c6a79ddcf22b159c9b2829a5ca8cf78339ad1a995f77b078a073d16ffdf4833d` |
| `multikernel/tools/blind_leak.py` | `3c867252517d17a9afc10f0ce4669e98c92579ae47d76ebadad3d453227bb8b6` | `2a83cd1e586c5ff85a976403f67e665c39715b2406bec1f3d6f7789d4b0236aa` |
| `multikernel/tools/boundary_fresh.sh` | `1066cbabc0592a51041a3a6f426fca112cefddb224ecdd15ba92ffd08aa73667` | `ad43de1c2af440dde1a9317dc849bfda8ec713e2196efb7a9cb63d59b3319fb0` |
| `multikernel/tools/boundary_replay.sh` | `18e46f1081aec602c07d26181dd9875ce5c8a5c7039ef6565d1b8b13367cce7a` | `b65acf10bac9f4e5d956307b15a96b973b0d8e52779d548aa8878694c478b191` |
| `multikernel/tools/boundary_resume.sh` | `8d497be01d960c0de61c2b7b37b7339d48e3fae522bc1183dce42c5dbc9afa61` | `1ccc9f3165e78c7e6088fc60b86bb9f56f23d91bd71cfc416fb1cb2e7b87e009` |
| `multikernel/tools/boundary_retry.sh` | `a8760762a6ec3e5b0b9211df5da9c44067d23453a28fd087cb45a17276b75034` | `970c64ea3beecf882ff80f7d10b442ed421c8e65f0ba168b1b7a0e0de520cb93` |
| `multikernel/tools/build_inventory.py` | `ca69d39acf722aa0e8f010dba622c16755b91970593541d04bbcc37faf35beaa` | `c7becd5ae3410888206d0607431047828cde62ba66a330ef897c74266b2988d2` |
| `multikernel/tools/combined_default.sh` | `7e3d6bcac56a0f228242f714ea96f483f918374d927518c5f8c8058dd779c60b` | `6066a13fe3e1eb7e13f80dc734f6e63af8233346ebe7d265d6afff117b472c1f` |
| `multikernel/tools/combined_rerun.sh` | `f1e95f0b2f016f8162fe20c18d48180d85f403a5920f06ac1862236ac51d6628` | `1df67e3616dd1b59901f3107a8c6f72d715a818eb53c1dac4ec4c71f0109e110` |
| `multikernel/tools/count_bars.py` | `f17fadea1f6a8b91fc0a94cbca2ac43c557489b2393402f39353e31ad8e7d409` | `e0effb7254d6ee4dbcd5d08596a3ff2d8fc17ac802b03baf7b5c3ea702d04629` |
| `multikernel/tools/delivered_lean.py` | `7742b245e28e111d456175857d423e004a31363c8abc6eee0bdb0730f7ca507b` | `44873a25590bcda972eb1b91ff7f0270c21ad866c63eb2bad456c96f56d0ed54` |
| `multikernel/tools/gap_amended.py` | `4bbe24fbf9be81e90b65470128636bc1ee2fd0edbd5411aa81ad3cbf8763ae96` | `cda0b39a92081689c5d7268bd0e9f4164e29674e1257df48b6a292fb09ee3bb3` |
| `multikernel/tools/gen_blind.py` | `8978de411b21dfb7d7c47cf92f0337b1a1998f7c3f2ed908cbf364d1c715a3f1` | `c43214b44567a35d9de7518e3a3b1b28b76181a737d8730b64da3843f9c4c804` |
| `multikernel/tools/gen_fidelity.py` | `980bb11833db793aab864807f9f94f790bfb7ec81d4892aa0575407dc9b4d3c7` | `7b315597170a18d125bedfe4e27611320fd108698cdda0e46c79de25878adb58` |
| `multikernel/tools/gen_inventory.py` | `f3aad64405e756de9832dfaf064b938bd13ac799aeeceeb505ffe9c8d25e9736` | `e74d34ad0d298d3ec32d19883a5351cf82094b0d0f5e7d44dfb7e8bf48dda48a` |
| `multikernel/tools/lint_claims.py` | `f756a5b374eadf9885d52eba75cc61548dc4590b493a1d812ef5658b68fe71e9` | `d7904cc4a50a4f1263d5d69aa792f932eb376c7e9ae83118be37140221efe930` |
| `multikernel/tools/mk_verdict.py` | `7e19c53e13ac8c426ae697387bd72cd40d14298b77212d9cd4ef08fc53c39ad4` | `e353fb31050f24c99cf3ddff172a4ad59722eab0c9701e1c8daba678acdcf5e9` |
| `multikernel/tools/multikernel-check.sh` | `b6a7cc43f8b2bd964c4c45dab3479456567c92c254b111de1b39d77bd9ab2e0b` | `d6678c9047fb0e72a4869bce69124fe609f4ff94df7f5f628359dc824f695f79` |
| `multikernel/tools/precheck_run.sh` | `3b7a5d3f340ed70ba61c937f46235f1ed090a2d5d2d8b0c4d37106206a9d0985` | `1293a82bebda7655c09816dff3fc716f830e7eb5f034f187aefb741fb154bc3f` |
| `multikernel/tools/probe_deps.sh` | `8ec0d37304c7bce83c650e7d71c577561613c4550e4676a43e18a1cbf6a9322a` | `5c487b3f96a11771ffce29846d4519e644181633431a9363a5fc3df8835712f4` |
| `multikernel/tools/rejects_vs_kills.py` | `c5791fe720a3aea4b7a6225f2115d8609f8efcf39007bee299206b09ae27dc84` | `5442ff92cfa0617f3146b55359a3acf3e124b04847c4829d414cff9eb50b07b7` |
| `multikernel/tools/report_quotes.py` | `edb1518ce3a541dc07fda70e573ba1fd292372fddad9d9bb3646dababaf310ee` | `ee8ed40263aac2ea7c8d00f8d747166f374be931f82d8b30f74583bb0a62b5c5` |
| `multikernel/tools/resume_20261128.sh` | `a4b757b4aa7e32d17b850f77b85ea69bb4784ad8e2928f1ed2f0cc1da644df2c` | `cf60e2452fc360617e90a48cc10417f67f302e892c2bf959d712dd1e2bca0a76` |
| `multikernel/tools/run_core.sh` | `3e852b975b82a08a3942fe8a104df811912eb9e50a1bb0d20f6df544e6408936` | `33e83483baf8623fca6de0072f51a359fb0d6d5e0aea79c3e3aaa0bcacdfe050` |
| `multikernel/tools/run_core_cmp.sh` | `35f694c8e1c53109755a9dd6ca9de6aab8491c5509c806c5d76836d0398b5ea2` | `acca3b23dd641b77b50e3055143924b0c0674477b14feff70a7c7007a29bfd79` |
| `multikernel/tools/scan_headlines.py` | `1ed2944004fb798c4ef1d03ce0d13b9baaf6add9900dc80490d52bf367c17283` | `1017ca042590e037f1666f2b2e98b222b3181576981b4a29ba5bbf657e271ea6` |
| `multikernel/tools/wait_then_after_build.sh` | `58291e324d828ca8411317ca66a2227b21f46103b2830ea62af83566fdc50192` | `059293627d4f3234cea27a4a504a0812565174703ad7cb2252d1c8125f64c1d5` |
| `multikernel/tools/wall3_names.py` | `b38f77fc10560ab0f10a92d36f557853d0a22ccafa8c072f560e9daed469117e` | `bfb12d40ad544653c42f8f2073c2a77c43279962e84dc1b0b5aceb4ea0bf6df2` |
