# Reproducing the Lean proof

[DeterministicCPE.lean](DeterministicCPE.lean) contains the full proof. [Replay.lean](Replay.lean) checks the object compiled from it. You need Git, [Elan](https://github.com/leanprover/elan), a recent curl, tar and network access for setup. The proof is independent of Python and the numerical experiments.

**Already have a clean mathlib v4.19.0 checkout with the imports built?** From the release proof directory run `sh recheck.sh /path/to/mathlib4` on a POSIX system with `mktemp` and `awk`. The [wrapper](recheck.sh) checks the Git and Lean revisions, compiles into a new temporary directory, verifies the replay report, then removes its temporary files. Verify the release hashes before executing it.

## 1. Prepare a clean checkout

Use a fresh shell with no Lean path or toolchain overrides. Begin in the release proof directory, in a short writable path outside any Lean project. Compare the files’ SHA-256 digests with the release hashes using `sha256sum DeterministicCPE.lean Replay.lean recheck.sh` or `Get-FileHash -Algorithm SHA256 -LiteralPath 'DeterministicCPE.lean','Replay.lean','recheck.sh'`. Stop on any nonzero exit status. In PowerShell, check `$LASTEXITCODE` after native commands.

**POSIX shell**

```sh
set -eu
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git cpe-check
cd cpe-check
```

**PowerShell**

```powershell
$ErrorActionPreference = 'Stop'
$proofRoot = (Get-Location).Path
$env:CUDA_VISIBLE_DEVICES = ''
$env:LEAN_NUM_THREADS = $env:RAYON_NUM_THREADS = '1'
$env:OMP_NUM_THREADS = $env:OPENBLAS_NUM_THREADS = $env:MKL_NUM_THREADS = $env:NUMEXPR_NUM_THREADS = '1'
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git cpe-check
if ($LASTEXITCODE -ne 0) { throw 'Clone failed' }
Set-Location -LiteralPath 'cpe-check'
```

Run the version checks and cache setup inside `cpe-check` in either shell.

```text
git rev-parse HEAD
lean --version
lean --githash
```

Expect mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` and Lean 4.19.0 `6caaee842e9495688c1567e78c0e68dbb96942aa`. Elan selects the checkout’s `lean-toolchain`. Keep the original [lake-manifest.json](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/lake-manifest.json). Its `rev` fields pin all eight packages, including the inherited `Cli` dependency. Skip `lake update`, which can advance branch references.

| Lake package | Pinned commit |
|---|---|
| plausible | `77e08eddc486491d7b9e470926b3dbe50319451a` |
| LeanSearchClient | `25078369972d295301f5a1e53c3e5850cf6d9d4c` |
| importGraph | `e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b` |
| proofwidgets | `c4919189477c3221e6a204008998b0d724f49904` |
| aesop | `5d50b08dedd7d69b3d9b3176e0d58a23af228884` |
| Qq | `fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02` |
| batteries | `f5d04a9c4973d401c8c92500711518f7c656f034` |
| Cli | `02dbd02bc00ec4916e99b04b2245b30200e200d0` |

## 2. Fetch imports, compile and replay

Fetch the proof’s 14 direct imports and their dependencies in one command.

```text
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.GCongr Mathlib.Tactic.NormNum Mathlib.Data.Fintype.Pigeonhole Mathlib.Tactic.LinearCombination Mathlib.Tactic.Push Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.ByContra Mathlib.Tactic.Contrapose
```

The cache tool can fetch ProofWidgets assets and leantar 0.1.15. Check for missing cache entries even on exit zero. If a module is absent, build its object from the pinned sources with a command such as `lake build +Mathlib.Tactic.Linarith:olean`, substituting the missing module name.

In a **POSIX shell**, return to the proof directory and invoke the wrapper.

```sh
cd ..
sh recheck.sh ./cpe-check
```

In **PowerShell**, stay in `cpe-check`. Use the quoted arguments below so PowerShell passes the dotted option names intact. The object stays in a fresh temporary directory for inspection.

```powershell
$stage = New-Item -ItemType Directory -Path (Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString('N')))
$object = Join-Path $stage.FullName 'DeterministicCPE.olean'
$flags = @('-j1','-DElab.async=false','-Dinternal.cmdlineSnapshots=false','-DwarningAsError=true',"--root=$proofRoot")
lake env lean @flags '-o' $object (Join-Path $proofRoot 'DeterministicCPE.lean')
if ($LASTEXITCODE -ne 0 -or (Get-Item -LiteralPath $object).Length -eq 0) { throw 'Compilation failed' }
lake env lean @flags '--run' (Join-Path $proofRoot 'Replay.lean') $object
if ($LASTEXITCODE -ne 0) { throw 'Replay failed' }
```

Require a silent compilation, zero exit codes, empty standard error and no diagnostics. Check for all 35 `checked root` lines listed in `requiredRoots`, the three axiom type checks and a final `PASS`. Reference output includes these lines.

```text
objects=1 replayed=942 theorems=561
skipped implementations=43
no logical dependencies on skipped implementations
from zero imports: kernel calls=8543 constants=9240
PASS
```

## 3. Interpret the result

The first pass reads the new object as data, replays its logical declarations against the imported environment, rejects project axioms and checks that no logical declaration reaches a skipped executable implementation. The second pass begins with an empty kernel environment. It checks the project’s logical declarations and their library dependencies, including bootstrap types, in dependency order. It compares regenerated declarations and checks both the names and types of `propext`, `Classical.choice` and `Quot.sound`. The 9,240 constants include kernel-generated entries.

Both passes use Lean’s own kernel. The kernel, runtime, object reader, checker and integrity of the toolchain and inputs remain trusted. The root checks establish theorem status by name. To assess the model, read `Langford.shared_counterexample`, `Langford.strict_coupling_cases` and their hypotheses in the proof source.

The thread settings request one Lean worker. Native helpers and cache downloads may run concurrently. These commands impose no hard operating-system thread or memory cap.
