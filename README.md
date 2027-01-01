# Dehn functions of subgroups of products of free groups

[Hexagon publication](https://hexagonmath.org/2612.11063) · [Paper](paper.pdf) · [Lean statement](Challenge.lean) · [Lean proof](DehnSPF/Main.lean)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Question** (Bridson's conjecture on Dehn functions, as stated in [Conjecture 1.1 of Ascari, Bertolotti, Italiano, Llosa Isenrich and Migliorini](https://arxiv.org/abs/2406.19860)): "Every finitely presented subgroup of a direct product of free groups has polynomially bounded Dehn function."

**Answer:** Yes. This is the theorem `DehnSPF.hasPolynomialDehnFunction`. As in the paper that states the conjecture, a direct product has finitely many factors. The free groups can have any rank. Lean checks the whole proof, which depends only on the libraries [mathlib](https://github.com/leanprover-community/mathlib4) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti).

## Details

- **Known before:** [Dison](https://arxiv.org/abs/0810.4060) proved polynomial bounds for the finitely presented subgroups of type F<sub>n−1</sub> in a product of n free groups, which include all finitely presented subgroups for n ≤ 3. The five authors above proved the uniform bound N<sup>9</sup> for them. The structure of these subgroups is due to [Bridson, Howie, Miller and Short](https://arxiv.org/abs/1205.6175). The paper has the full credits.
- **New, as far as we know:** the bound for all finitely presented subgroups. We searched arXiv, Hexagon, Zenodo, zbMATH, GitHub and the web, but not MathSciNet or Google Scholar.
- **Not covered:** the degree of the polynomial. It may depend on the subgroup, and we give no bound on it.
- **A further consequence, not checked in Lean:** together with Theorem B of the paper above, our theorem implies that all finitely presented residually free groups have polynomially bounded Dehn functions. This goes beyond the question. We cite Theorem B and haven't formalized it.
- **Written by:** GPT-6.3 Astra found the main argument. Claude Opus 5.6 found the version of its algebraic half that is given here, and wrote the Lean code and the paper. GPT-6.3 Astra audited the statement and the match between paper and Lean proof. Not peer reviewed.

## Checking the Lean proof

[`Challenge.lean`](Challenge.lean) holds only the statements and the definitions they use, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

Some facts about free groups come from [Tau Ceti](https://github.com/TauCetiProject/TauCeti). The first build compiles the part of it that is used, which takes a few minutes.

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
