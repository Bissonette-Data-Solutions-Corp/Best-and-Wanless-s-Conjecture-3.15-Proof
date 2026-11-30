# A four-corner congruence for near-transversals of Latin squares

**[Read the paper (PDF)](Trevor-Bissonette-Proof-of-Best-and-Wanless-Conjecture-3.15.pdf)**

This repository contains a Lean 4 proof of Conjecture 3.15 from Darcy Best and Ian M. Wanless’s *Parity of transversals of Latin squares*. [Read the main theorem](BestWanless315.lean#L1607) · [Browse the full proof](BestWanless315.lean)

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

The first run downloads dependencies and precompiled Mathlib files. `lake build` then compiles `BestWanless315.lean` locally. Wait for `Build completed successfully` and exit code `0`. The last target can take several minutes. Lean may suggest adding a `module` header. That advisory appeared in the successful Windows build.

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
| Latin-square hypotheses and deleted-row/column counts | [`IsLatin` and `near`](BestWanless315.lean#L24) |
| Bijection between the permutation count and sets of cells | [`Bridge.near_eq_cellNear`](BestWanless315.lean#L891) |
| Four deleted-row/column counts expressed by inclusion–exclusion | [`Bridge.four_eq_axis`](BestWanless315.lean#L1116) |
| Coefficient identity and cancellation | [`BWQuartet.top_relation`](BestWanless315.lean#L545) and [`BWRectangle.grouped_zero`](BestWanless315.lean#L1526) |
| Final theorem and worked example | [`BestWanless.conjecture_3_15`](BestWanless315.lean#L1607) and [`exampleFive`](BestWanless315.lean#L1615) |

## Reproducibility

The checked environment uses Lean `4.37.0-rc1` and Mathlib commit `528ca31598184ba635a5304e2fcf628f3f89a68e`. The repository includes the exact revisions of the transitive dependencies. [Lean toolchain](lean-toolchain) · [Lake configuration](lakefile.toml) · [Dependency lockfile](lake-manifest.json)

The Windows-verified `BestWanless315.lean` has this SHA-256 digest.

```text
144b49aad66281a1e3f62ac061cb25f1d528ddc9c30196661b17ca73627ed7a4
```

To compare the checksum, use `certutil -hashfile BestWanless315.lean SHA256` on Windows, `shasum -a 256 BestWanless315.lean` on macOS, or `sha256sum BestWanless315.lean` on Linux.

## Credits and license

Trevor Bissonette initiated and directed the investigation and independently ran the Windows verification. ChatGPT (OpenAI) participated in developing the mathematical argument and writing and testing the Lean formalization.

Darcy Best and Ian M. Wanless stated Conjecture 3.15 in *Parity of transversals of Latin squares*, **Algebraic Combinatorics** 3 (2020), 539–557. [Original paper, DOI 10.5802/alco.103](https://doi.org/10.5802/alco.103)

The code and documentation are available under the [Apache License 2.0](LICENSE).
