# A lower bound for deterministic reductions in conditional probability estimation

**Rastko Maslic** · 12 December 2026

[Read the paper](DeterministicCPE.pdf) · [LaTeX source](DeterministicCPE.tex) · [Lean proof](proof/DeterministicCPE.lean) · [Reproduction instructions](proof/README.md)

## Result and scope

Theorem 2.3 and Corollary 2.4 address the deterministic alternative in [Langford's COLT 2010 problem](https://www.learningtheory.org/colt2010/papers/OpenProblemLangford.pdf). Let $T$ be the sum of the worst-case call budgets for training on one example and predicting one probability. A uniform squared-loss regret multiplier $C$ on $k$ labels requires

$$
T \ \ge\ \frac{(1+\lfloor\log_2 k\rfloor)^{3/2}}{\sqrt{125\cdot 299008}\,(1+C)} .
$$

The binary population law samples an example, then one of its updates uniformly. We score the common completed testing function. Training may interleave updates and tests, with the first action unrestricted. If the first action must be an update, the counterexample can also return the oracle to its initial state on every supported label. The adverse records have equal positive length, so pooling occurrences gives the same law.

Section 6.1 gives two different timing conventions for which the conclusion would be false. The theorem concerns deterministic routines. It leaves open the optimal exponent and makes no claim about randomized reductions or a learner retaining private state over a stream.

## Where to check the argument

Start with the definitions of the experiment in §2. The finite oracle and the mathematical comparison are part of the statement. The following line numbers refer to [the proof source](proof/DeterministicCPE.lean) in the namespace `Langford`.

| Paper | Lean declarations | Lines |
|---|---|---|
| §2. Calls and budgets | `GridOracle`, `BoundedTraining`, `AfterTraining` | 2323, 4215, 5973 |
| §2. Binary risk and comparison | `Record.binaryRisk`, `Record.scalarRisk`, `jointCost`, `SharedGuarantee` | 485, 2523, 5579, 5981 |
| Theorem 2.3 | `shared_bound`, `shared_scalar_exclusion`, `shared_rate` | 6116, 6125, 6307 |
| Corollary 2.4 | `shared_counterexample`, `shared_above_cutoff` | 6194, 6330 |
| Lemma 3.1 | `select_paths_switch`, `joint_replay`, `private_extract` | 299, 5502, 5683 |
| Lemma 4.1 and Theorem 5.1 | `diagonal_masking`, `focused_bound` | 3990, 3867 |
| Examples 6.1 and 6.2 | `Timing.initial_bound`, `Timing.occurrence_bound` | 6436, 6455 |

In `SharedGuarantee`, `scalar = false` uses the feature-conditional mean and `scalar = true` the global mean. Setting `cyclic = true` restricts the comparison to returns to the starting state. The corresponding theorems require an update first in that case. The paper's $T$ is the Lean sum `T + R` in `shared_rate`.

## Checking the files and proof

From the extracted top-level directory, check the nine files listed in [SHA256SUMS](SHA256SUMS). The manifest detects accidental changes. Its integrity depends on the source of the archive.

```sh
sha256sum -c SHA256SUMS
```

In PowerShell the equivalent check is

```powershell
$entries = Get-Content -LiteralPath .\SHA256SUMS
if ($entries.Count -ne 9) { throw 'Unexpected manifest length' }
foreach ($entry in $entries) {
    $digest, $file = $entry -split '  ', 2
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $file -ErrorAction Stop).Hash -ne $digest) {
        throw "Checksum mismatch for $file"
    }
}
```

Follow the [proof guide](proof/README.md) to compile with Lean 4.19.0 and the pinned Mathlib checkout. The [checker](proof/Replay.lean) replays the submitted logical declarations and then checks them with their dependencies in a kernel environment built from zero imports. Both passes use Lean's kernel. Compare the result with [the reference output](proof/replay.txt). The check requires neither a numerical solver nor Python.

## Rebuilding the paper

The source contains its bibliography. In a fresh directory with a copy of `DeterministicCPE.tex`, run `tectonic DeterministicCPE.tex`. The supplied PDF was built with Tectonic 0.17.0 with `SOURCE_DATE_EPOCH=1797033600`. Some TeX bundles report three non-UTF-8 characters in legacy comments in `algorithm2e.sty`. In clean builds the stock bundle and a local copy with only those comments recoded to UTF-8 produced byte-identical PDFs. No local style file is required.
