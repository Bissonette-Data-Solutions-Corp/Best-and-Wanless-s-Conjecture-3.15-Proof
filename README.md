# A four-corner congruence for near-transversals of Latin squares

**[Read the paper (PDF)](Trevor-Bissonette-Proof-of-Best-and-Wanless-Conjecture-3.15.pdf)**

This repository contains a Lean 4 proof of Conjecture 3.15 from Darcy Best and Ian M. Wanless’s *Parity of transversals of Latin squares*. [Read the main theorem](BestWanless315.lean#L1609) · [Browse the full proof](BestWanless315.lean)

For a Latin square $L$ of order $n$, let $t_{rc}$ count the ways to choose one cell from every remaining row and every remaining column after deleting row $r$ and column $c$, with all chosen symbols distinct. For every choice of rows $a,b$ and columns $c,d$, including repeated indices, the proof establishes

$$
t_{ac}+t_{bc}+t_{ad}+t_{bd} \equiv 0 \pmod{4}.
$$

## Run the proof

Install Git and **elan**, the Lean toolchain manager. Elan installs the Lean version specified by this project. On Windows, open a new Command Prompt after installing so `git` and `lake` are on your path. [Git downloads](https://git-scm.com/downloads) · [Lean installation guide](https://lean-lang.org/install/manual/)

Run each line in order in Windows Command Prompt, PowerShell, or a macOS or Linux terminal.

```sh
git clone https://github.com/Bissonette-Data-Solutions-Corp/Best-and-Wanless-s-Conjecture-3.15-Proof.git bw315-proof
cd bw315-proof
lake exe cache get
lake build
```

GitHub also runs the build and the axiom check on a fresh Linux runner. Open a run and select the `verify` job to read its log. [See verification runs](https://github.com/Bissonette-Data-Solutions-Corp/Best-and-Wanless-s-Conjecture-3.15-Proof/actions/workflows/verify.yml)

The first run downloads dependencies and precompiled Mathlib files. `lake build` then compiles `BestWanless315.lean` locally. Wait for `Build completed successfully` and exit code `0`. The proof target can take several minutes. Lean warns about the intentional placeholder in the independent Palomar Challenge; the Solution does not use that placeholder.

## Check the theorem and its axioms

Run this additional check from the same directory. It verifies the stated theorem type and fails if the compiler reports a different axiom list. A successful run exits with code `0`. [Inspect the check](Verify.lean)

```sh
lake env lean Verify.lean
```

To see the theorem, its axioms, the Lean version, and the worked order-five example printed again, run the proof file directly. This also works after Lake reports that the build is up to date.

```sh
lake env lean BestWanless315.lean
```

The expected axiom report is

```text
'BestWanless.conjecture_3_15' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A `sorry` placeholder used by the theorem would appear as `sorryAx` in this report. The order-five matrix printed afterward comes from a separate executable example. The theorem itself quantifies over every order.

## Read the formalization

| Part of the argument | Lean declaration |
| --- | --- |
| Latin-square hypotheses and deleted-row/column counts | [`IsLatin` and `near`](BestWanless315.lean#L28) |
| Bijection between the permutation count and sets of cells | [`Bridge.near_eq_cellNear`](BestWanless315.lean#L893) |
| Four deleted-row/column counts expressed by inclusion–exclusion | [`Bridge.four_eq_axis`](BestWanless315.lean#L1118) |
| Coefficient identity and cancellation | [`BWQuartet.top_relation`](BestWanless315.lean#L547) and [`BWRectangle.grouped_zero`](BestWanless315.lean#L1528) |
| Final theorem and worked example | [`BestWanless.conjecture_3_15`](BestWanless315.lean#L1609) and [`exampleFive`](BestWanless315.lean#L1617) |

## Reproducibility

The checked environment uses Lean `4.37.0-rc1` and Mathlib commit `528ca31598184ba635a5304e2fcf628f3f89a68e`. The repository includes the exact revisions of the transitive dependencies. [Lean toolchain](lean-toolchain) · [Lake configuration](lakefile.toml) · [Dependency lockfile](lake-manifest.json)

The original Windows-verified file and its checksum are preserved at
[commit `e235b6c`](https://github.com/Bissonette-Data-Solutions-Corp/Best-and-Wanless-s-Conjecture-3.15-Proof/tree/e235b6c9a70570b3abf39fd3468434065ff81143).
This branch adds module declarations and exposes the statement interface;
the mathematical proof is unchanged.

## Palomar verification package

[`Challenge.lean`](Challenge.lean) states the theorem independently and
contains one intentional `sorry`. [`Solution.lean`](Solution.lean) imports
the original proof and does not import the Challenge. The comparator checks
the theorem statement and the permitted axioms. The Challenge includes
concrete, auditable definitions rather than definition holes. [`formalization.yaml`](formalization.yaml) documents the
result and its provenance.

For a local Linux run with bubblewrap and unprivileged user namespaces,
use `lake exe cache get` followed by `lake comparator --config comparator.json`.
Palomar's service also registers the external kernels from the pinned Lean
toolchain. See the [preparation guide](https://palomar-registry.org/how-to-submit)
and [submission form](https://submit.palomar-registry.org/). This package
does not itself constitute a registry submission or peer review.

## Credits and license

Trevor Bissonette initiated and directed the investigation and independently ran the Windows verification. ChatGPT (OpenAI) participated in developing the mathematical argument and writing and testing the Lean formalization.

Darcy Best and Ian M. Wanless stated Conjecture 3.15 in *Parity of transversals of Latin squares*, **Algebraic Combinatorics** 3 (2020), 539–557. [Original paper, DOI 10.5802/alco.103](https://doi.org/10.5802/alco.103)

The code and documentation are available under the [Apache License 2.0](LICENSE).
