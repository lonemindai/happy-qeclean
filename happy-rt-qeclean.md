# Exact Ryu–Takayanagi for a HaPPY Network, Machine-Checked on QECLean

### Stabilizer contraction, a certified boundary state, and a kernel-checked min-cut formula for all contiguous regions of the 13-tile hexagon network

**LoneMind AI**

*This Markdown version is converted from [`happy-rt-qeclean.tex`](happy-rt-qeclean.tex), the source of record. The typeset version is [`happy-rt-qeclean.pdf`](happy-rt-qeclean.pdf).*

Throughout, $`\mathbb{F}_2`$ denotes the field with two elements.

## Contents

1. [Introduction](#1-introduction)
2. [Background and definitions](#2-background-and-definitions)
3. [Methods: certificates, bridges and the trusted base](#3-methods-certificates-bridges-and-the-trusted-base)
4. [The tile: a perfect tensor that is QECLean's five-qubit code](#4-the-tile-a-perfect-tensor-that-is-qecleans-five-qubit-code)
5. [The stabilizer-contraction rule](#5-the-stabilizer-contraction-rule)
6. [The 13-tile boundary state](#6-the-13-tile-boundary-state)
7. [Stabilizer entropy: generic results](#7-stabilizer-entropy-generic-results)
8. [Exact Ryu–Takayanagi for the 13-tile network](#8-exact-ryutakayanagi-for-the-13-tile-network)
9. [Cost of the certificate route](#9-cost-of-the-certificate-route)
10. [Related work and scope of the novelty claim](#10-related-work-and-scope-of-the-novelty-claim)
11. [Limitations and future work](#11-limitations-and-future-work)
12. [Artifact](#12-artifact)
- [References](#references)

## Abstract

The HaPPY codes of Pastawski, Yoshida, Harlow and Preskill realise an exact, discrete Ryu–Takayanagi (RT) formula. In a network of perfect tensors, the entanglement entropy of a boundary region equals the number of legs cut by a minimal cut through the network. We formalise one complete instance of that statement, with the entropy taken to be the stabilizer entropy of the boundary state's stabilizer group, in Lean 4, on the definitions of the QECLean stabilizer-code library. The instance is the hexagon network of thirteen six-leg $`[[5,1,3]]`$ perfect tensors, with 42 boundary qubits and 18 internal edges. We prove four things. (i) A stabilizer-contraction rule for arbitrary finite networks of integer-valued qubit tensors: a signed Pauli that fixes the product of the tile tensors, and whose $`X`$-part agrees on both ends of every internal edge and whose $`Z`$-part has even weight on every internal edge, restricts, with the same sign, to a Pauli that fixes the contracted state. (ii) The contracted 42-qubit boundary state is nonzero, and the one-dimensional codespace of a QECLean stabilizer group, built from 42 certified boundary generators with their true signs, is spanned by that state. (iii) For every one of the 1722 contiguous boundary regions, the stabilizer entropy $`|A|-\log_2|S_A|`$ of that group equals the minimum cut. (iv) Several generic results: a counting theorem for region subgroups of any stabilizer group, the resulting rank formula for the entropy, independence of the entropy from generator phases, the complement symmetry $`S(A)=S(A^c)`$ for pure stabilizer states, and RT for the one-tile family of every size, for codes whose stabilizer group is perfect. Every theorem cited here is checked by Lean's kernel, with no `sorry` and no `native_decide`, and depends only on `propext`, `Classical.choice` and `Quot.sound`. The step from stabilizer entropy to the von Neumann entropy of the reduced density matrix is only half formalised, and RT for HaPPY tilings of growing radius is open. We state both as limitations.

## 1. Introduction

The Ryu–Takayanagi formula [[2]](#ref-rt) states that the entanglement entropy of a boundary region in a holographic theory is the area of a minimal bulk surface. HaPPY codes [[1]](#ref-happy) are finite toy models in which a discrete version holds exactly. A negatively curved disk is tiled, a perfect tensor is placed on every tile, and the tensors are contracted along shared edges. For a connected boundary region $`A`$, the entropy of $`A`$ then equals the number of legs cut by a minimal cut [[1, Theorem 2]](#ref-happy). Harlow later showed how an RT formula follows from the error-correcting structure itself [[3]](#ref-harlow). On paper, the HaPPY argument for stabilizer tiles combines three ingredients:

1. the stabilizer formula for entanglement entropy, $`S(A)=|A|-\log_2|S_A|`$, where $`S_A`$ is the subgroup of stabilizers supported in $`A`$ [[4]](#ref-fattal), [[5]](#ref-hamma);
2. a rule for which products of tile stabilizers survive contraction and act on the boundary state;
3. a min-cut computation on the network graph.

QECLean [[6]](#ref-qeclean) is a Lean 4 library with machine-checked definitions of Pauli groups, stabilizer groups and codes, code presentations, symplectic check matrices and code distance. It contains none of the three ingredients above: it has no tensor contraction, no entropy and no graphs or cuts. This paper builds the three ingredients on QECLean's own definitions, at QECLean's own pins, and assembles them into a kernel-checked RT theorem for one complete HaPPY network.

**Contributions.**

1. A generic *stabilizer-contraction rule* for finite networks of integer-valued qubit tensors (Section [5](#5-the-stabilizer-contraction-rule)).
2. The *contracted HaPPY boundary state* of the 13-tile hexagon network, proved nonzero. Its 42 boundary generators are certified with their true signs, and the stabilizer group they generate has a one-dimensional codespace spanned by the state (Section [6](#6-the-13-tile-boundary-state)).
3. *Exact RT for all 1722 contiguous boundary regions* of that network, with the stabilizer entropy of a QECLean stabilizer group on one side and an exhaustively defined minimum cut on the other (Section [8](#8-exact-ryutakayanagi-for-the-13-tile-network)).
4. Generic stabilizer-entropy results for any QECLean stabilizer group: the region-subgroup counting theorem, the rank formula, phase independence, complement symmetry, the spectral half of the identification with von Neumann entropy (for any density matrix that satisfies the stabilizer-projector identity, which we do not prove for the reduced state), and RT for the one-tile family of every size, for codes whose stabilizer group is perfect (Section [7](#7-stabilizer-entropy-generic-results)).
5. A certificate-plus-bridge method that makes these kernel computations feasible. On the 42-generator commutation check it is about 355 times faster than QECLean's `decide` route on the same statement, and it finishes an independence check that the `decide` route cannot complete on the test host (Section [9](#9-cost-of-the-certificate-route)).

**What is not claimed.** No new physics is claimed. The theorems formalised here are known on paper [[1]](#ref-happy), [[4]](#ref-fattal). Our RT statement is the kind of statement HaPPY's Theorem 2 proves on paper for connected regions, here checked exhaustively for one network. The entropy in our RT theorem is the stabilizer entropy, a defined quantity. We prove that any density matrix satisfying the stabilizer-projector identity has von Neumann entropy equal to it, but we do not prove that the reduced state of the boundary state satisfies that identity (Section [11](#11-limitations-and-future-work)). The novelty claim is scoped in Section [10](#10-related-work-and-scope-of-the-novelty-claim) to exactly what our prior-art survey covers.

## 2. Background and definitions

**QECLean.** We import, and do not re-derive, the QECLean definitions of `StabilizerGroup`, `StabilizerCode`, `Presentation`, the check matrix `checkMatrix`, the symplectic image `sympImage`, the independence predicate `rowsLinearIndependent` with its `RankCertificate`, the Pauli matrices `toMatrix`, the codespace, and the $`[[5,1,3]]`$ code `FiveQubit_5_1_3` with its distance theorem. The project depends on QECLean v0.2.0 at commit `47876ae4e0e204e850ae30993d12a3c22c6e4511`, with QECLean's toolchain `leanprover/lean4:v4.36.0-rc2` and QECLean's mathlib pin `527b85abc1b6f08038d22339005d98d5233dc7e8`.

**Definitions we add.** QECLean has no notion of entropy, perfect tensor, graph, cut or tensor contraction, so these are defined here. A reader checking this work should read these definitions, because the theorems mean only what they say.

> **Definition 1** (stabilizer entropy [[4]](#ref-fattal)). For a stabilizer group $`S`$ on $`n`$ qubits and a region $`A\subseteq\{0,\dots,n-1\}`$, let $`S_A=\{g\in S : g \text{ acts as } I \text{ on every qubit outside } A\}`$, and $`S(A)=|A|-\log_2|S_A|`$ (in bits).

In Lean the definition uses `Nat.log` and truncated subtraction. Both are exact here: the counting theorem below makes $`|S_A|`$ a power of two, and for every region of our RT theorem the soundness proof derives $`\log_2|S_A|\le|A|`$ exactly.

> **Definition 2** (perfect tensor, HaPPY Definition 2). A tensor $`T`$ with $`n`$ qubit legs is *perfect* if, for every bipartition of the legs into $`A`$ and $`A^c`$ with $`|A|\le|A^c|`$, $`T`$ viewed as a map from $`A`$ to $`A^c`$ is proportional to an isometry, i.e. its Gram matrix $`T^\dagger T`$ is a positive multiple of the identity.

The integer-entry version `Perfect` has a decision procedure; the complex-entry version `PerfectC` uses the conjugate transpose.

> **Definition 3** (minimum cut). For a boundary region $`A`$ of the 13-tile network, join every boundary leg in $`A`$ to a source node and every boundary leg in $`A^c`$ to a sink node. A *partition* puts each tile on the source side or the sink side. It cuts an internal edge or a boundary leg when the two ends lie on different sides. Then `IsMinCut`$`(A,c)`$ holds when every one of the $`2^{13}`$ partitions cuts at least $`c`$ legs and some partition cuts exactly $`c`$.

**Tensors and Paulis.** In Section [5](#5-the-stabilizer-contraction-rule), a tensor on a finite leg set $`\iota`$ is a function $`(\iota\to\mathbb{F}_2)\to\mathbb{Z}`$, and for $`x,z\in\mathbb{F}_2^\iota`$ the Pauli $`Z^zX^x`$ acts by $`(W_{x,z}f)(a)=(-1)^{z\cdot a}f(a+x)`$. Contraction along a set $`E`$ of internal edges sums over one shared bit per edge. If each leg $`l`$ has a role, either boundary leg $`b`$ or an end of internal edge $`k`$, then $`(\operatorname{contract}f)(y)=\sum_{w\in\mathbb{F}_2^E}f(\operatorname{assemble}(y,w))`$.

## 3. Methods: certificates, bridges and the trusted base

**Everything is checked by the kernel.** All finite computations are run by Lean's kernel through `decide +kernel` or plain `decide`. No `native_decide`, `sorry`, `axiom`, `implemented_by` or `extern` occurs in the project. Every `#print axioms` line reports only the three standard axioms or a subset of them.

**Untrusted proposers, trusted checkers.** Large searches are done outside Lean, and their output is a certificate that a small Boolean checker verifies inside the kernel. A wrong certificate makes the checker return `false`, so the proposer is never trusted. Three kinds of certificate are used.

- *Rank.* For a region's masked check matrix, a certificate names an independent row subset, checked by QECLean's own `RankCertificate`, and an XOR span certificate for the remaining rows. A passing check fixes mathlib's `Matrix.rank`; the Gauss–Jordan routine that proposes the certificates is untrusted.
- *Min-cut.* A certificate gives a tile partition that cuts $`c`$ legs, and $`c`$ edge-disjoint walks from the source to the sink. Edge-disjoint walks force every partition to cut at least as many legs as there are walks (a Menger-type lower bound, proved for this graph type), so a passing certificate proves `IsMinCut`$`(A,c)`$.
- *Contraction.* For each boundary generator, a certificate lists tile stabilizers whose ordered product, signs tracked, meets the edge conditions of [Theorem 4](#theorem-4) and restricts to the generator with a stated sign.

**Bridges to QECLean.** The checkers work on bitmasks, natural numbers whose bits are the $`X`$ and $`Z`$ parts of a Pauli string. Each checker has a soundness theorem that turns `true` into a statement about QECLean's definitions, not about the bitmasks. The mask encoding is proved to be QECLean's own row layout: The mask parity is QECLean's commutation: QECLean's check matrix of the mask elements, and its column-zeroed version for a region, are the bit matrices of the masks: The mask independence check gives QECLean's `rowsLinearIndependent`: QECLean's matrix of a mask is a phased, signed bit flip. The first bridge covers masks without $`Y`$ factors; the second covers all masks: The helper vectors equal QECLean's `F2Mask` definitions:

**Splitting large kernel computations.** One large decision procedure can exhaust memory, so the work is split into many small modules. The RT statement is checked in 42 row modules, one per starting leg. Each row module took between 0:45 and 2:16 wall time and between 5.3 and 6.9 GB of resident memory. The amplitude of the boundary state at the all-zero configuration is a sum of $`2^{18}`$ terms, one per assignment of the 18 internal edges. It is reindexed over $`\mathbb{N}`$ and split into 512 blocks of 512 terms. numpy proposes each block value and the kernel re-checks every one.

**Builds.** The first-round project's full build ran 6901 jobs and ended with "Build completed successfully". The extended project, which contains the first-round modules unchanged, ran a full build of 18791 jobs, exit status 0. Its axiom listing has 78 `#print axioms` lines, every one of them standard.

## 4. The tile: a perfect tensor that is QECLean's five-qubit code

The tile is the six-leg tensor of [[1, eq. (A.5)]](#ref-happy), the $`[[5,1,3]]`$ encoding map with the logical leg as a sixth leg. We represent it as an integer-valued function on the 64 basis configurations.

> <a id="theorem-1"></a>**Theorem 1** (the tile is perfect). The six-leg $`[[5,1,3]]`$ tensor is a perfect tensor. So is every nonzero complex multiple of it, including the normalised state, in the complex sense of Definition 2.

The integer check is decided by `perfectB`, which is proved equivalent to `Perfect`; integer perfectness implies complex perfectness, and complex perfectness is invariant under nonzero scaling: As a negative control, three Bell pairs on six legs are not perfect:

> <a id="proposition-2"></a>**Proposition 2** (the tile is QECLean's code). On the five physical legs, the six tile generators are QECLean's `FiveQubit_5_1_3` stabilizers $`g_1,\dots,g_4`$ and its logical $`X`$ and $`Z`$; on the logical leg they act as $`I,I,I,I,X,Z`$. The tile tensor, as a QECLean six-qubit vector, is nonzero and is fixed by QECLean's matrix of each of the six generators. The tile code's distance three is QECLean's own theorem `FiveQubit_5_1_3.code_has_distance_three`, cited rather than re-proved (our `tile_code_distance` is that theorem applied).

## 5. The stabilizer-contraction rule

> <a id="proposition-3"></a>**Proposition 3** (Pauli product rule). $`W_{x_1,z_1}W_{x_2,z_2}=(-1)^{z_2\cdot x_1}W_{x_1+x_2,\,z_1+z_2}`$.

Folding this rule over any list of Paulis that fix $`f`$ gives a signed Pauli $`s\,W_{X,Z}`$ that still fixes $`f`$, with the sign $`s`$ tracked exactly. A tile stabilizer placed on its own tile fixes the product tensor $`\prod_t g_t`$:

> <a id="theorem-4"></a>**Theorem 4** (contraction rule). Let a finite network assign every leg a role, boundary leg or end of an internal edge. Suppose the $`X`$-part of $`W_{x,z}`$ takes the same value on both ends of every internal edge (that is, $`x=\operatorname{assemble}(x_b,x_e)`$), and its $`Z`$-part has even weight on every internal edge. Then $`\operatorname{contract}(W_{x,z}f)=W_{x_b,z_b}(\operatorname{contract}f)`$, where $`z_b`$ is the $`Z`$-part on the boundary legs. Consequently, a signed Pauli that fixes $`f`$ restricts to a Pauli, with the same sign, that fixes $`\operatorname{contract}f`$.

The theorem is generic in the leg set, the boundary and the edge set: it holds for every finite network of integer-valued qubit tensors, not only for HaPPY networks.

## 6. The 13-tile boundary state

**The network.** The hexagon network has 13 tiles with six legs each, so 78 legs in total. Each leg is either one of the 42 boundary legs or one of the 36 ends of the 18 internal edges, and each leg is used exactly once. The role map is tied to the boundary and edge data: The boundary state is the contraction of the 13 tile tensors along the 18 internal edges:

**Generators as tile products.** Each of the 42 boundary generators, written as a 120-bit vector over $`\mathbb{F}_2`$, lies in the span of the 78 tile-generator rows (13 tiles $`\times`$ 6 generators). Its 36 syndrome coordinates are zero, so the product agrees on both ends of every internal edge. Its other 84 coordinates are QECLean's symplectic vector of the generator. The tile rows are the generators of [[1, eq. (A.5)]](#ref-happy) placed on the tiles bit by bit: The same 42 generators, with phase $`+1`$, form a QECLean `Presentation` of a $`[[42,0]]`$ code: they are pairwise commuting and linearly independent by QECLean's predicates.

**True signs.** A kernel certificate for each generator turns [Theorem 4](#theorem-4) into QECLean's statement that the matrix of the signed generator maps the boundary state to itself, with the $`Y`$-phase $`(-i)^{k}`$, where $`k`$ is the number of $`Y`$ factors, accounted for: Of the 42 generators, 18 have sign $`-1`$ and 24 have sign $`+1`$, as recorded in the certified flag list. A numeric contraction in numpy, evaluated at the all-zero boundary configuration, agrees with all 42 signs. Flipping the sign of generator 0 makes the kernel reject its certificate.

> <a id="theorem-5"></a>**Theorem 5** (the boundary state is nonzero). The boundary state $`\psi_H`$ has amplitude $`-8`$ at the all-zero boundary configuration; in particular $`\psi_H\neq0`$.

The numeric contraction gives the same value. Without this theorem every stabilizer claim about $`\psi_H`$ would hold trivially for the zero vector.

**A QECLean stabilizer group.** QECLean builds a stabilizer group from generators that commute pairwise and do not generate $`-I`$. Commutation follows from the phase-free check, since phases are central. The condition $`-I\notin\langle L\rangle`$ is not checked separately: it follows from $`\psi_H\neq0`$, since $`-I`$ would map $`\psi_H`$ to $`-\psi_H`$.

> <a id="theorem-6"></a>**Theorem 6** (codespace dimension). For every QECLean stabilizer group $`S`$ on $`n`$ qubits, $`\dim(\text{codespace})\cdot|S|=2^n`$. For the group of the boundary state, $`|S|=2^{42}`$, so its codespace is one-dimensional and every codespace vector is a multiple of $`\psi_H`$.

## 7. Stabilizer entropy: generic results

> <a id="theorem-7"></a>**Theorem 7** (counting theorem). For every QECLean stabilizer group $`S`$ on $`n`$ qubits and every region $`A`$, $`|S_A|=2^{\dim V-\dim V'}`$, where $`V`$ is QECLean's symplectic image of $`S`$ and $`V'`$ is its image under the map that zeroes the columns of $`A`$.

> <a id="theorem-8"></a>**Theorem 8** (rank formula). For every QECLean $`[[n,0]]`$ presentation and region $`A`$, $`S(A)=|A|-(n-\operatorname{rank}M_A)`$, where $`M_A`$ is the check matrix with the columns of $`A`$ zeroed. Equivalently, $`S(A)=|A|-\log_2|\{g\in S:\operatorname{support}(g)\subseteq A\}|`$ in QECLean's `support` vocabulary.

> <a id="theorem-9"></a>**Theorem 9** (phases do not matter). Any stabilizer group generated by the same Pauli operators as a QECLean presentation, with arbitrary phases, has the same stabilizer entropy on every region.

> <a id="theorem-10"></a>**Theorem 10** (complement symmetry). For every QECLean $`[[n,0]]`$ code and every region $`A`$, $`S(A)=S(A^c)`$. The proof shows that the symplectic image of a pure stabilizer code equals its own symplectic orthogonal.

> <a id="theorem-11"></a>**Theorem 11** (von Neumann entropy, spectral half). Let $`S_{\mathrm{vN}}(\rho)=\sum_i-\lambda_i\ln\lambda_i`$ over the eigenvalues of a Hermitian matrix $`\rho`$. If $`\operatorname{tr}\rho=1`$ and $`\rho^2=c\rho`$ with $`c>0`$, then $`S_{\mathrm{vN}}(\rho)=-\ln c`$ and $`\operatorname{rank}\rho\cdot c=1`$. If moreover $`c=|S_A|/2^{|A|}`$ for a stabilizer group $`S`$ and region $`A`$, then $`S_{\mathrm{vN}}(\rho)=S(A)\ln 2`$.

> <a id="theorem-12"></a>**Theorem 12** (RT for the one-tile family, every size). Call a stabilizer group *perfect* if only its identity element is supported on a region of at most half the qubits. For every $`n`$, every QECLean $`[[n,0]]`$ code whose group is perfect, and every region $`A`$, $`S(A)`$ is the minimum cut of the one-tile network. That minimum is taken over its two partitions (tile with $`A`$, tile with $`A^c`$), and its value is $`\min(|A|,n-|A|)`$.

## 8. Exact Ryu–Takayanagi for the 13-tile network

A contiguous region is a run of $`1\le\ell\le41`$ consecutive boundary legs starting at leg $`0\le s\le41`$, taken cyclically. There are $`42\times41=1722`$ such regions.

> <a id="theorem-13"></a>**Theorem 13** (RT, phase-free presentation). For every start $`s<42`$ and every length $`0<\ell<42`$, the stabilizer entropy of the $`[[42,0]]`$ presentation on the region of $`\ell`$ consecutive legs starting at $`s`$ is its minimum cut.

Each of the 1722 regions is certified separately, with a rank certificate for the entropy and a cut-plus-walks certificate for the minimum. The definition of $`S(A)`$ uses truncated natural subtraction, and the soundness proof derives the exact value, so no truncation hides in the statement.

> <a id="theorem-14"></a>**Theorem 14** (RT for the contracted HaPPY state). Let $`\psi_H`$ be the contraction of the 13 tile tensors along the 18 internal edges. Then $`\psi_H\neq0`$, and $`\psi_H`$ lies in the codespace of the QECLean stabilizer group generated by the 42 signed boundary generators, which have the same Pauli operators as the presentation of [Theorem 13](#theorem-13). For each of the 1722 contiguous boundary regions $`A`$, the stabilizer entropy of that group on $`A`$ equals the minimum cut of $`A`$.

[Theorem 14](#theorem-14) follows from [Theorem 13](#theorem-13) by phase independence, since the signed group and the phase-free presentation have the same symplectic image.

## 9. Cost of the certificate route

[Table 1](#table-1) compares QECLean's `decide` route with the certificate-plus-bridge route on identical Lean statements. Check time is Lean's own profiler total for elaboration, tactic execution, kernel type checking and typeclass inference, with import time excluded. Wall-clock figures are not reported, because the test host was shared and its load varied.

<a id="table-1"></a>**Table 1.** Profiler check time on identical statements.

| Statement (identical in both routes) | QECLean `decide` | certificate + bridge |
|:---|---:|---:|
| $`[[5,1,3]]`$ generators commute | 0.144 s | 0.034 s |
| $`[[5,1,3]]`$ generators independent | 0.327 s | 0.043 s |
| six tile generators commute | 0.376 s | 0.197 s |
| 42 boundary generators commute | 115.427 s | 0.325 s |
| 42 boundary generators independent | no result (see text) | 1.081 s |

For pairwise commutation of the 42 generators, the certificate route is about 355 times faster (115.427 s against 0.325 s); measured in user CPU, the `decide` route took 114.54 s and 107.44 s in two passes. For independence of the 42 generators, the `decide` route did not finish. In two runs, `lean` itself grew past 12 GB of resident memory within 1:31 and 2:20 of wall time and was killed by the host's memory guard. That route ranges over $`2^{42}`$ coefficient vectors; we infer, but did not measure, that a larger machine would not rescue it. For the rank of each region's matrix there is no QECLean decision procedure to compare against, since `Matrix.rank` is not computable.

## 10. Related work and scope of the novelty claim

**Formal quantum error correction.** QECLean [[6]](#ref-qeclean) formalises stabilizer codes, presentations, code families, and distance combinators; we build on it. Lean-QEC [[7]](#ref-leanqec) certifies code distance through a verified SAT reduction. QECert [[8]](#ref-qecert) formalises asymptotic QEC theory. In Coq, recent work verifies QEC programs with an assertion logic [[9]](#ref-qecprog), and CoqQ, SQIR, QWIRE and QuantumLib formalise quantum programs and linear algebra. None of these contains entropy of stabilizer states, perfect tensors, tensor-network contraction or RT.

**Formal quantum information and tensor networks.** Two recent Lean papers use tensor networks for other purposes: certified spectral gaps of spin chains (arXiv:2611.11049) and a canonical form for tree decision diagrams (arXiv:2611.10842); neither treats stabilizer states, contraction rules for stabilizers, or RT. physlib [[13]](#ref-physlib) and Lean-QuantumInfo define von Neumann entropy and partial traces. Lean-QIT [[11]](#ref-leanqit) builds formal infrastructure for quantum information theory, and Lean-Quantum [[12]](#ref-leanquantum) formalises data processing for the sandwiched Rényi relative entropy. TNLean [[10]](#ref-tnlean) formalises matrix-product-state and PEPS theory, including graph-indexed PEPS contraction, cluster-state stabilizers, partial traces and von Neumann entropy. It is the nearest prior art for our contraction layer, but it has no rule that tile stabilizers pass through contraction to the boundary, and it uses a different Lean and mathlib pin. Isabelle's AFP has partial traces and max-flow min-cut theorems for flow networks, but no stabilizer entropy, perfect tensors or holographic codes.

**Earlier and contemporaneous Lean work on perfect tensors and HaPPY-style models.** Our repository sweep found four public Lean projects with substantive theorems near ours. Others state RT as an axiom, as `True`, or as an identity between real numbers for continuum areas; those are listed in the search record.

- `zblore/fc-ame-6-2` (October 2026) proves that a six-qubit absolutely maximally entangled (AME) state exists, with the prism graph state as witness, against the AME definitions of Google DeepMind's Formal Conjectures (Open Quantum Problem 35). Sibling projects resolve other AME cases, for example `zblore/fc-ame-4-2` (none exists for four qubits) and `KitaKen1/ame-11-10-lean`. A six-qubit AME state is a six-leg qubit perfect tensor [[1]](#ref-happy), so perfectness of a six-leg qubit tensor at the tensor level was machine-checked before this work.
- `sneed-and-feed/adelic-spectral-zeta` (September 2026) proves that a five-qubit cycle-graph state is AME(5,2) (all one- and two-qubit reductions maximally mixed), and that an encoding map it calls the HaPPY encoding is an isometry. Beyond the central tensor, that map copies each boundary bit to three legs rather than contracting perfect tensors, and its tree-network "contraction" `holographicContract` is a fixed diagonal matrix that does not use its tensor argument. Its RT statements define the entropy as the minimal cut length times $`\ln 2`$, so they hold by definition and say nothing about the entropy of a state.
- `addison-jpg/pnp-general` (files committed on 24 November 2026, US Central time, shortly before this work began) proves stabilizer-level facts about the six-qubit perfect state and the five-qubit code, in a symplectic $`\mathbb{F}_2`$ model of Paulis up to phase. Every nonzero element of the six-generator group has weight at least four, every Pauli on three legs extends uniquely to a group element, and the group is Lagrangian. In a separate file it proves graph-only lemmas about an RT-style minimum-cut value (complement symmetry, submodularity, monogamy of mutual information). It also proves that the two reduced states of a bipartite pure state have equal von Neumann entropy, and that the Schmidt rank is at most the bond dimension when the amplitude matrix factors through a bond. The file states that the contraction of a general network is not formalised, and the repository's frontier file lists HaPPY beyond the stabilizer core as open.
- `kaplan196883/QIQT-H` states and proves a max-flow min-cut theorem for finite real-capacity networks and calls it exact RT; its files also contain `sorry`, and we did not check that theorem's axiom dependencies. Either way it is a statement about graphs, not about entropies of states. `0thernes/ultrametrica` contains a short proof, read by us but not built, of complement symmetry of a graph cut cost.

None of these defines a contraction of perfect tensors along the edges of a network with cycles, a stabilizer entropy or region-subgroup count, or proves that the entropy of a network state equals a minimum cut. We therefore claim no priority for perfectness of a six-leg tile (at the tensor or the stabilizer level), for graph-only min-cut lemmas, or for entropy symmetry of bipartite pure states. The commit dates, the files read and our reading of each are recorded in the search record of this paper.

**The novelty claim, scoped.** Within the reach of our prior-art search, we found no machine-checked formalisation of any of the following: (a) a stabilizer-contraction rule for tensor networks; (b) a contracted HaPPY boundary state and its certified stabilizers; (c) the region-subgroup counting theorem or the rank formula for stabilizer entropy; (d) an RT equality between the stabilizer entropy of a tensor-network state (the entropy $`|A|-\log_2|S_A|`$ of its stabilizer group) and a minimum cut. The search covered the following. We grepped every proof source file (`.lean`, `.v` or `.thy`) of QECLean, mathlib, physlib, TNLean, Lean-QuantumInfo, Formal Conjectures, CoqQ, SQIR, QWIRE, QuantumLib and the Isabelle AFP. We ran arXiv API queries (22 in all) over titles, abstracts and comments. Semantic Scholar answered two of our eight distinct queries; the rest, and every OpenAlex query, were refused by rate limits, so those two services are covered only by those two answers. We also cloned and grepped all 424 repositories returned by GitHub repository searches for quantum topics in Lean, Coq, Isabelle and Agda for the key terms; the 54 of them that mention stabilizers with entropy, or min-cuts, were searched further for a stabilizer-entropy or region-subgroup formalisation, with none found. Every search ran on 25 November 2026 against the then-current head of each repository. The search does not cover paper bodies outside arXiv metadata; code in repositories whose names, descriptions and READMEs never match our queries (GitHub's code search, which needs an account, was not used); other code hosts; or private repositories. These theorems are new only as far as that search reaches. The queries, hit counts and assessments are recorded in full.

## 11. Limitations and future work

The first-round work recorded three open items: the contraction rule (item N), the von Neumann identification (item 3a(i)) and general RT (item 3d). Their status follows.

**Item N, the contraction rule: closed for this network.** In the first-round work, the RT theorem was about the QECLean state generated by 42 certified tile products, and the rule that such products stabilize the contracted state was a stated hypothesis. The second round of the work proved the rule for every finite network ([Theorem 4](#theorem-4)). It applied the rule to the 13-tile network with certified signs, proved the contracted state nonzero, and transferred RT to the group of that state ([Theorem 14](#theorem-14)). The rule is proved for integer-valued tensors with one qubit per leg, which covers the HaPPY tile. Networks with complex tile entries or higher bond dimension are not covered.

**Item 3a(i), stabilizer entropy versus von Neumann entropy: half open.** Our RT theorem is about the stabilizer entropy $`|A|-\log_2|S_A|`$. The spectral half of the identification is proved: a density matrix obeying $`\rho^2=(|S_A|/2^{|A|})\rho`$ with unit trace has von Neumann entropy $`S(A)\ln2`$. The missing half is that the reduced state $`\rho_A=\operatorname{tr}_{A^c}|\psi_H\rangle\langle\psi_H|/\langle\psi_H|\psi_H\rangle`$ equals $`2^{-|A|}\sum_{g\in S_A}g|_A`$ and so obeys that identity. That needs a partial trace over a subset of qubits, the pure-state projector identity, and the vanishing partial trace of non-identity Paulis. None of these exists in QECLean or mathlib at our pin. physlib and TNLean have partial traces, but on other pins. Until this closes, "entropy" in our RT theorem means stabilizer entropy, and the paper does not claim a von Neumann RT formula.

**Item 3d, general RT: open.** RT is proved for one network, and for the one-tile family when the code's stabilizer group is perfect. It is not proved for HaPPY tilings of growing radius. Two things are missing. First, a symbolic description of a radius-$`r`$ tiling, giving its generator list and min-cut as functions of $`r`$, so that the statement can be written at all. Second, a formal version of HaPPY's greedy-geodesic argument [[1, Theorem 2]](#ref-happy) for the region-subgroup size on a negatively curved tiling. Neither exists in our development.

**Other limits.**

- Only contiguous regions are covered: 1722 of the $`2^{42}-2`$ nonempty proper regions. HaPPY's own theorem also covers only connected regions [[1, Theorem 2]](#ref-happy).
- The perfectness decision procedure is integer-only. No tensor with genuinely complex (not real-multiple) entries is shown perfect; the HaPPY tile does not need one.
- The definitions we add (stabilizer entropy, perfect tensor, minimum cut, contraction, von Neumann entropy, and the one-tile cut) are part of the trusted statement. They are given in Section [2](#2-background-and-definitions) or in the theorem that uses them, and a reader must check them.
- The timing figures come from one shared host and are reported as CPU and profiler time.

## 12. Artifact

The Lean sources are in the [`lean/`](lean/) directory of the repository that accompanies this paper. The build pins Lean `v4.36.0-rc2`, QECLean v0.2.0 at `47876ae4`, and QECLean's mathlib pin (`lean/lake-manifest.json`). The project sets the per-module option `weakLeanArgs = ["-j1"]`, which bounds memory and changes no build trace.

## References

1. <a id="ref-happy"></a>F. Pastawski, B. Yoshida, D. Harlow, J. Preskill. Holographic quantum error-correcting codes: toy models for the bulk/boundary correspondence. JHEP 06 (2015) 149; arXiv:1503.06237.
2. <a id="ref-rt"></a>S. Ryu, T. Takayanagi. Holographic derivation of entanglement entropy from AdS/CFT. Phys. Rev. Lett. 96 (2006) 181602; arXiv:hep-th/0603001.
3. <a id="ref-harlow"></a>D. Harlow. The Ryu–Takayanagi formula from quantum error correction. Commun. Math. Phys. (2017), doi:10.1007/s00220-017-2904-z; arXiv:1607.03901.
4. <a id="ref-fattal"></a>D. Fattal, T. S. Cubitt, Y. Yamamoto, S. Bravyi, I. L. Chuang. Entanglement in the stabilizer formalism. arXiv:quant-ph/0406168 (2004).
5. <a id="ref-hamma"></a>A. Hamma, R. Ionicioiu, P. Zanardi. Bipartite entanglement and entropic boundary law in lattice spin systems. Phys. Rev. A 71 (2005) 022315; arXiv:quant-ph/0409073.
6. <a id="ref-qeclean"></a>S. Jain, N. Raveendran, A. Albarghouthi. Specifying & verifying quantum error-correcting codes. arXiv:2611.21236 (2026). Library QECLean v0.2.0, commit 47876ae4.
7. <a id="ref-leanqec"></a>M. Ehatamm, Y. Lee, X. Wu, R. Tao. End-to-end formalization of quantum error correction. arXiv:2605.16523 (2026).
8. <a id="ref-qecert"></a>K. He, J. Chen, E. Xiong, Z. Ni, L. Zhang, X. Wang. QECert: formal foundations for quantum error-correction theory in Lean. arXiv:2611.05047 (2026).
9. <a id="ref-qecprog"></a>Q. Huang, L. Zhou, W. Fang, M. Zhao, M. Ying. Efficient formal verification of quantum error correcting programs. Proc. ACM Program. Lang. 9 (PLDI) (2025) 1068–1093; arXiv:2504.07732.
10. <a id="ref-tnlean"></a>S. Lu, E. Tjoa, J. I. Cirac. Multi-agent autoformalization of tensor network theory. arXiv:2607.07857 (2026). Library TNLean.
11. <a id="ref-leanqit"></a>C. Zhu et al. Lean-QIT: towards a formal infrastructure for quantum information theory. arXiv:2607.09632 (2026).
12. <a id="ref-leanquantum"></a>K. Kasaura et al. Lean-Quantum: toward AI-assisted formalization of quantum information. arXiv:2607.05492 (2026).
13. <a id="ref-physlib"></a>physlib (PhysLean), Lean library, <https://github.com/leanprover-community/physlib>.
