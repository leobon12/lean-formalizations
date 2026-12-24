# Verification record

The release contains 8,661 byte-preserved Lean modules from ten selected source snapshots:

| Source commit | Included modules | Scope |
| --- | ---: | --- |
| `14bd3363a07c0197d324bacabbff072e3f9a00c5` | 1,007 | 319 BouRabeeGwynne, 31 ReflectedWalk, 657 ReflectedGMS |
| `8c270ff3965b979e2bf27828a2f28c746eabd19b` | 2,866 | 2,846 QuantumZipper and 20 required LQGDimension support modules |
| `32156ac07851dc378a0a00e3140f15646ffe38bf` | 2,449 | 2,362 LQGMetric and 87 additional LQGDimension support modules |
| `ec3738f9c8df2e584e35ad8ef816b581cf217160` | 72 | 64 MeshOnly and 8 additional LQGDimension support modules |
| `5c9b1cf3eacb5c8d42c90c55d02a4a2e8b6566ab` | 35 | 34 MeshRates and 1 additional BouRabeeGwynne module |
| `6eb5a29e8fb37c70823e6966d3cad60e400e874a` | 163 | 163 GaussianLQG |
| `a69d1d3ff0550bd33713f02ebbd602ca97e98848` | 4 | 4 GaussianLQG (docstring-only updates of Core/MainDefs, Core/Setup, Assembly/Provider, Uniform/InterfacesLFPP) |
| `ab73b5b7338fe49917894eac509a727ef7a39efc` | 160 | 160 HigherDimLFPP |
| `cda0ca791aa47c86fb1f8f99835b702d17ba244b` | 140 | 138 SmallGammaGeodesics and `GaussianLQG`, `GaussianLQG.Uniform.RSW` (library aggregator modules) |
| `22770ff221dba08ca55daf25606b31f5c6b4b8cb` | 1,310 | 1,310 HigherDimLQGMetric |
| `e673af9df85cce0c4a373317a508da7bc93dd62a` | 455 | 454 HigherDimLQGContinuity and `HigherDimLQGMetric.Sec4.Bridge` |

`source-manifest.json` records the 57 selected entry modules, their exact transitive local import closure,
original relative paths, direct imports, source commits and SHA-256 hashes. The original release's 1,007
modules and the 2,866 Quantum Zipper release modules are unchanged. New module rows have an explicit `source_commit`; older rows inherit the manifest's
original `source_commit`. Only selected proof dependencies are included, without private development history,
worker conversations, scratch files, manuscripts or unrelated projects.

## Source checks

`python3 scripts/verify.py --scan-only` checks:

- Each included file matches its source hash, byte count, module path and import list.
- The module set is exactly the transitive local import closure of the selected roots.
- All local imports resolve and are classified consistently.
- No `sorry`, `admit`, `axiom` or `sorryAx` tokens occur outside comments and strings in proof modules.
  The scan also rejects `debug.skipKernelTC`, `implemented_by`, and unsafe definitions or theorems.
- Proof directories contain no extra files, and the public source contains no symbolic links or private
  working directories.

A source scan is not a kernel check. Compilation establishes a formal proof of the Lean statement;
the result READMEs explain its mathematical scope and differences from the source paper.

## Verification evidence

The original public snapshot `93aade873b75f3236472baa5da06aead387cece1` passed a fresh build of all
1,007 project modules and the release certificate in
[GitHub Actions run 36507686824](https://github.com/leobon12/lean-formalizations/actions/runs/36507686824).
Its verification artifact records 1,007 freshly compiled modules, no reused project modules, and the
three standard axioms listed below. That successful run and its artifact were inspected for this release.

For Quantum Zipper, the upstream clean clone at `31604bd70c37138cab1357b20862851f501e23a6` passed
its build, source scan and audit (17 theorem/witness axiom reports), followed by
`leanchecker --fresh QuantumZipper` with exit code 0. The saved build, audit and kernel-replay logs were
inspected on 2026-09-30. The published source snapshot at `8c270ff3965b979e2bf27828a2f28c746eabd19b`
has no Lean, toolchain or dependency-lockfile changes from that certified commit.

The public release's **combined certificate passed** after export. It reused compiled modules from the
successful original public CI artifact and the certified Quantum Zipper clone, after checking source
equality, and compiled the combined certificate afresh. The whole-declaration audit checked 51,169 project
declarations and 138,649 reachable declarations; its only axioms were `propext`, `Classical.choice` and
`Quot.sound`. See the [machine-readable result](results/quantum-zipper/verification.json), including the
certificate hash. This was an incremental certificate check, distinct from a fresh rebuild of all 3,873
modules. The audit caches the loaded module-name list once, avoiding repeated reconstruction during traversal.

The complete Quantum Zipper public release at `bbffc9e49d5aa93300b98e24793c1d1b8647638a` subsequently
passed its fresh rebuild and combined certificate in
[GitHub Actions run 36792894039](https://github.com/leobon12/lean-formalizations/actions/runs/36792894039).

### LQG metric release

The new entrypoint is `LQGMetric.Assembly.MainFinal`. Its exact import closure has 3,400 project
modules: 2,362 LQGMetric, 931 QuantumZipper and 107 LQGDimension. The 951 modules shared with
the previous public snapshot are byte-identical, so the export adds 2,449 files without changing
any previously released proof module. All new files are copied byte-for-byte from source commit
`32156ac07851dc378a0a00e3140f15646ffe38bf`. Lean and all dependency revisions match the existing release.

The upstream certification report records a successful build, a `leanchecker --fresh` replay of
the full closure, and a per-module replay of all 3,399 project modules at commit
`0adbf04172dbadb6c33ece7cc5867b828e2e4a7b`. It records only `propext`, `Classical.choice` and
`Quot.sound` for `theorem11_proved`, `theorem12_proved` and `main_result`. Later source commits
add `LFPP/EventMeasurable.lean` and the two explicit-measurability companions; the upstream
release reports their successful build and five-result axiom audit. These are upstream
verification reports, distinct from an independent fresh build of the exported snapshot.

The public source scan checks all 6,322 files, their hashes and exact import closure. The combined
certificate now checks the LQG metric headline types, the GFF existence witness, both measurability
companions, and every declaration in the included LQGMetric modules as well as the earlier libraries.
The [result guide](results/lqg-metric/) documents the statement conventions and the source corrections.

The **combined public certificate passed** after export. It was compiled afresh against previously
built project modules after checking byte equality with the prior public release and the current
upstream checkout. The current upstream audit log was inspected: all five LQG metric declarations
reported exactly the standard three axioms. The public certificate then checked **84,734 project
declarations and 176,114 reachable declarations**, with only `propext`, `Classical.choice` and
`Quot.sound`. The [machine-readable record](results/lqg-metric/verification.json) includes the
certificate and manifest hashes. This is an incremental certificate check; the separate public
workflow performs the fresh rebuild of all 6,322 project modules.

The publication's GitHub Actions workflow independently runs the default fresh rebuild. Consult the
[workflow history](https://github.com/leobon12/lean-formalizations/actions/workflows/verify.yml)
for the result attached to the exact public commit; earlier successful runs do not certify a later commit.

## Reproduce the checks

Lean is pinned to `v4.34.0-rc2`, and Mathlib to `a4c8ef0a69f52ec80525d5086bb3542f4660faaf`.
`lake-manifest.json` retains the exact dependency pins used by both source workspaces.
After installing [elan](https://github.com/leanprover/elan), Git and Python 3:

```sh
git clone https://github.com/leobon12/lean-formalizations.git
cd lean-formalizations
lake exe cache get
python3 scripts/verify.py
```

The default verifier compiles all 8,661 project modules from source in dependency order with at most two
Lean processes, then compiles `Certificate.lean`. It stops on compilation failure. Logs and a
machine-readable result are written under the ignored `.lake/verification/`. This mode does not use
pre-existing project oleans. `python3 scripts/verify.py --cached` explicitly permits reuse of project
oleans while still compiling the certificate afresh; the result distinguishes these modes.

The certificate checks the exact types and axiom dependencies of the four previously released proof
declarations, all eight Quantum Zipper Section 1 results, and its three companion results. It also checks
seven supporting non-vacuity declarations, including the unconditional forward-coupling addendum setup,
and the five LQG metric declarations described above.
Their precise scope is described in the [Quantum Zipper README](results/quantum-zipper/).

Finally, the certificate traverses the dependency graph of **every declaration originating in an included
project module**, allowing only `propext`, `Classical.choice` and `Quot.sound` as axioms. This covers the
included LQGDimension support modules as well as the five formalization libraries. It does not by itself
establish source-paper correspondence.


## AI research companions (11 October 2026)

The small-parameter LQG-dimension [focused certificate](results/small-gamma-dimension/Check.lean) was compiled afresh against 115 source-matched cached modules. It checked the exact named theorem types, the GFF-existence witness, absence of `sorry`, and 4,418 project declarations with 69,331 reachable declarations. Only `propext`, `Classical.choice`, and `Quot.sound` occurred. The [verification record](results/small-gamma-dimension/verification.json) gives the source commit, package pins, and output. This is an incremental check, not a fresh dependency rebuild.

The [mesh-only](results/mesh-only/) and [reflected singular-set](results/reflected-gms/) guides expose their exact proof entrypoints and clarify manuscript scope. The source scan covers the complete release manifest, including the newly included MeshOnly modules.

## Mesh-only rates (18 October 2026)

The new entrypoints are `MeshRates.Theorem11RateProof` and `MeshRates.Corollary12.Full`, with five
further modules holding named lemma-level results: `Section1Dirichlet`, `PathToBoundary`,
`Section2Comparison`, `Section4Clock` and `Section4Crossing`. Their import closure has 416 local
modules: 34 MeshRates, 318 BouRabeeGwynne and 64 MeshOnly. Of these, 381 were already released and
are byte-identical, so the export adds 35 files without changing any previously released proof
module. All new files are copied byte-for-byte from source commit
`5c9b1cf3eacb5c8d42c90c55d02a4a2e8b6566ab`. Lean and all dependency revisions match the existing release.

The upstream project check at that commit passed on 18 October 2026: a build of the `MeshRates`
library followed by its audit file. All 15 axiom reports listed only `propext`, `Classical.choice` and `Quot.sound`.

The public source scan passed for all 6,429 files. The 416-module closure was then **compiled afresh
from the exported files**, without cached project modules, and the
[focused certificate](results/mesh-only/Check.lean) passed. It checked the exact headline types,
absence of `sorry`, and the axioms of both headline results, the 13 named lemma-level results and the
earlier qualitative theorem. It then audited **4,086 project declarations and 75,076 reachable
declarations**, with only `propext`, `Classical.choice` and `Quot.sound`. See the
[machine-readable record](results/mesh-only/verification.json). This is a focused check of the new
closure; the public workflow performs the fresh rebuild of all 6,429 modules and the combined certificate.

## Small-γ LQG distance (19 October 2026)

The new entrypoint is `GaussianLQG.Frozen.MainTheorem`, which holds the frozen main theorem
`GaussianLQG.main_theorem` (Theorem 1.1 of the source note). Its import closure has 3,570 local modules:
167 GaussianLQG, 2,362 LQGMetric, 931 QuantumZipper and 110 LQGDimension. Of these, 3,403 were already
released and are byte-identical, so the export adds 167 files without changing any previously released
proof module. All new files are copied byte-for-byte from source commit
`6eb5a29e8fb37c70823e6966d3cad60e400e874a`. Lean and all dependency revisions match the existing release.

In the development workspace, `lake env leanchecker --fresh GaussianLQG.Frozen.MainTheorem` re-checked
every declaration of the theorem's import closure, Mathlib included, in a fresh environment. It **exited
with code 0**, with no errors, on 19 October 2026 (03:24–03:36 CEST, 12 min 5 s), with the Lean sources of
commit `6eb5a29e8`. These are identical to those of the seal commit
`c7347d22ca9460a4d68f0e02eb2bc6b73cf26028`. This is an upstream verification report, distinct from a check
of the exported snapshot.

The public source scan passed for all 6,596 files. All 3,570 closure files were checked byte-for-byte
against the sources of the development build, whose compiled modules Lake reported up to date. The 167
new modules were then **compiled afresh from the exported files**, with the verifier's per-module
settings (`lean -j1 -M8192`): 117 seconds of wall time with four processes, at most 11.2 seconds and
5.1 GB per module. The 3,403 previously released dependencies were reused from that build. The
[focused certificate](results/gaussian-lqg-distance/Check.lean) was compiled afresh against the new
modules and **passed**. It restates the theorem verbatim and checks that `main_theorem` proves it, prints
the seven frozen definitions, checks the dimension input (S1), derives (S6), the note's Lemma 2.1, for
every family of canonical metrics, and checks the uniform DDDF20 results. It rejects `sorry` and audits
**52,100 project declarations and 136,346 reachable declarations**, with only `propext`,
`Classical.choice` and `Quot.sound`. See the
[machine-readable record](results/gaussian-lqg-distance/verification.json). A copy of the combined
certificate without the imports and checks of the five libraries outside this closure also compiled,
including the new section and the extended whole-declaration audit (68,736 project declarations,
standard axioms only). These are incremental checks; the public workflow performs the fresh rebuild of
all 6,596 modules and the combined certificate.

To reproduce:

```sh
lake exe cache get
lake build GaussianLQG.Frozen.MainTheorem
lake env lean results/gaussian-lqg-distance/Check.lean
lake env leanchecker --fresh GaussianLQG.Frozen.MainTheorem
```

## Higher-dimensional LFPP (19 October 2026)

The new entrypoints are the seven frozen theorem modules `HigherDimLFPP.Frozen.MainTheorem`,
`DimensionComparison`, `KappaTwo`, `BandVecNormSq`, `FieldExists`, `LQGDimensionAsymptotics` and
`GFFCircleAverage`. `HigherDimLFPP.theorem11` is Theorem 1.1 of the source paper in every dimension d ≥
2; the [result guide](results/higher-dim-lfpp/) describes the other six. Their import closure has 3,562
local modules: 160 HigherDimLFPP, 2,362 LQGMetric, 931 QuantumZipper, 107 LQGDimension and 2 GaussianLQG.
Of these, 3,402 were already released and are byte-identical, so the export adds 160 files without
changing any previously released proof module. All new files are copied byte-for-byte from source commit
`ab73b5b7338fe49917894eac509a727ef7a39efc`, the commit that sealed `theorem11`. Lean and all dependency
revisions match the existing release.

In the development workspace, `lake env leanchecker --fresh HigherDimLFPP` re-checked, in a fresh
environment, every declaration in the import closure of the development root module `HigherDimLFPP`,
Mathlib included. That root module imports the seven frozen theorem modules and is not part of this
snapshot. The replay **exited with code 0**, with no errors, on 19 October 2026 (08:55–09:08 CEST, 12 min
34 s), on the Lean sources of commit `ab73b5b73`. This is an upstream verification report, distinct from
a check of the exported snapshot.

The public source scan passed for all 6,756 files. All 3,562 closure files, and the 2,088 further files
in the closure of the partial certificate below, were checked byte-for-byte against the sources of the
development build, whose compiled modules Lake reported up to date. The 160 new modules were then
**compiled afresh from the exported files**, with the verifier's per-module settings (`lean -j1 -M8192`):
459 seconds of wall time with one process, at most 18.0 seconds and 5.1 GB per module. The 3,402
previously released dependencies were reused from that build. The [focused
certificate](results/higher-dim-lfpp/Check.lean) was compiled afresh against the new modules and
**passed**. It restates the seven theorems verbatim and checks that the frozen declarations prove them,
prints the twenty frozen definitions, derives an LFPP exponent for an actual field in every dimension d ≥
2, and checks the existence of the exponent, the percolation statements that replace Ding–Gwynne–Zhuang's
duality argument, and both comparisons. It rejects `sorry` and audits **54,822 project declarations and
138,850 reachable declarations**, with only `propext`, `Classical.choice` and `Quot.sound`. See the
[machine-readable record](results/higher-dim-lfpp/verification.json). A copy of the combined certificate
without the imports and checks of the five libraries outside this closure also compiled, including the
new section and the extended whole-declaration audit (73,922 project declarations, standard axioms only).
These are incremental checks; the public workflow performs the fresh rebuild of all 6,756 modules and the
combined certificate.

To reproduce:

```sh
lake exe cache get
lake build HigherDimLFPP.Frozen.MainTheorem HigherDimLFPP.Frozen.DimensionComparison \
  HigherDimLFPP.Frozen.KappaTwo HigherDimLFPP.Frozen.BandVecNormSq HigherDimLFPP.Frozen.FieldExists \
  HigherDimLFPP.Frozen.LQGDimensionAsymptotics HigherDimLFPP.Frozen.GFFCircleAverage
lake env lean results/higher-dim-lfpp/Check.lean
lake env leanchecker --fresh HigherDimLFPP.Frozen.MainTheorem
```

## Small-parameter LQG geodesics (21 October 2026)

The new entrypoints are the three frozen theorem modules `SmallGammaGeodesics.Frozen.DeviationScale`,
`FunctionalTightness` and `GeodesicAeUnique`. `SmallGammaGeodesics.deviation_scale` and
`SmallGammaGeodesics.functional_tightness` are Theorems 1.1 and 1.2 of the source paper, and
`SmallGammaGeodesics.geodesic_ae_unique` is its (1.3) with a measurable choice of the geodesic; the
[result guide](results/small-parameter-lqg-geodesics/) describes them. Their import closure has 3,710
local modules: 138 SmallGammaGeodesics, 2,362 LQGMetric, 931 QuantumZipper, 169 GaussianLQG and 110
LQGDimension. Of these, 3,570 were already released and are byte-identical, so the export adds 140 files
without changing any previously released proof module. All new files are copied byte-for-byte from source
commit `cda0ca791aa47c86fb1f8f99835b702d17ba244b`, the commit that sealed both theorems. Lean and all
dependency revisions match the existing release.

The two new GaussianLQG files are aggregator modules that declare nothing and import only released
modules: `GaussianLQG.lean`, the root module of that library, which `SmallGammaGeodesics.Core.Setup`
imports, and `GaussianLQG/Uniform/RSW.lean`. Because `GaussianLQG.lean` lies next to the `GaussianLQG/`
directory, the source scan of `scripts/verify.py` now also collects the root file `<Library>.lean` of
each library when it exists; the other checks are unchanged.

In the development workspace, `lake env leanchecker --fresh SmallGammaGeodesics` re-checked, in a fresh
environment, every declaration in the import closure of the development root module
`SmallGammaGeodesics`, Mathlib included. That root module imports the three frozen theorem modules and is
not part of this snapshot. The replay **exited with code 0**, with no errors, on 21 October 2026
(11:10–11:22 CEST, 12 min 50 s), on the Lean sources of commit `cda0ca791`. This is an upstream
verification report, distinct from a check of the exported snapshot.

The public source scan passed for all 6,896 files. All 3,710 closure files, and the 2,080 further
files in the closure of the partial certificate below, were checked byte-for-byte against the
sources of the development build, whose compiled modules Lake reported up to date. The 140 new
modules were then **compiled afresh from the exported files**, with the verifier's per-module
settings (`lean -j1 -M8192`): 392 seconds of wall time with one process, at most 10.2 seconds and
5.2 GB per module. The 3,570 previously released dependencies were reused from that build. The
[focused certificate](results/small-parameter-lqg-geodesics/Check.lean) was compiled afresh against
the new modules and **passed**. It restates the three theorems verbatim and checks that the frozen
declarations prove them, derives an actual geodesic family to which Theorem 1.1 applies, prints the
three frozen definitions, and checks the conformal covariance of the LQG metric for maps conformal
near the closure of a bounded domain, the near-identity coupling and the section-level results. It
rejects `sorry` and audits **55,178 project declarations and 139,923 reachable declarations**, with
only `propext`, `Classical.choice` and `Quot.sound`. See the [machine-readable
record](results/small-parameter-lqg-geodesics/verification.json). A copy of the combined certificate
without the imports and checks of the five libraries that the development workspace does not build
(MeshOnly, BouRabeeGwynne, ReflectedWalk, ReflectedGMS and MeshRates) also compiled, including the
new section and the extended whole-declaration audit (77,000 project declarations, standard axioms
only). These are incremental checks; the public workflow performs the fresh rebuild of all 6,896
modules and the combined certificate.

To reproduce:

```sh
lake exe cache get
lake build SmallGammaGeodesics.Frozen.DeviationScale SmallGammaGeodesics.Frozen.FunctionalTightness \
  SmallGammaGeodesics.Frozen.GeodesicAeUnique
lake env lean results/small-parameter-lqg-geodesics/Check.lean
lake env leanchecker --fresh SmallGammaGeodesics.Frozen.DeviationScale
```

## Higher-dimensional exponential metrics (22 October 2026)

The new entrypoints are the eleven frozen theorem modules `HigherDimLQGMetric.Frozen.Theorem12`,
`Theorem14`, `Theorem14Sharp`, `StrongUniqueness`, `SharpWeakNonempty`, `DistExpSpec`,
`SubcriticalNonempty`, `NormLGFLawSpec`, `ConvKernelSmoothIntegral`, `SphereAvgSpec` and
`ConvMollifySpec`. `HigherDimLQGMetric.theorem12` and `HigherDimLQGMetric.theorem14` are Theorems 1.2 and
1.4 of the source paper; the [result guide](results/higher-dimensional-lqg-metric/) describes the other
nine. Their import closure has 2,720 local modules: 1,310 HigherDimLQGMetric, 733 QuantumZipper, 535
LQGMetric, 96 HigherDimLFPP, 36 LQGDimension and 10 GaussianLQG. Of these, 1,410 were already released
and are byte-identical, so the export adds 1,310 files without changing any previously released proof
module. All new files are copied byte-for-byte from source commit
`22770ff221dba08ca55daf25606b31f5c6b4b8cb`, the release commit; the last two frozen theorems were sealed
in `014982b3d`, and the exported files are the same at both commits. Lean and all dependency revisions
match the existing release.

In the development workspace, `lake env leanchecker --fresh HigherDimLQGMetric` re-checked, in a fresh
environment, every declaration in the import closure of the development root module `HigherDimLQGMetric`,
Mathlib included. That root module imports the eleven frozen theorem modules and is not part of this
snapshot. The replay **exited with code 0**, with no errors, on 22 October 2026 (01:45–01:53 CEST, 8 min
5 s), on the Lean sources of commit `22770ff22`. This is an upstream verification report, distinct from a
check of the exported snapshot.

The public source scan passed for all 8,206 files. All 2,720 closure files, and the 4,380 further
files in the closure of the partial certificate below, were checked byte-for-byte against the
sources of the development build, whose compiled modules Lake reported up to date. The 1,310 new
modules were then **compiled afresh from the exported files**, with the verifier's per-module
settings (`lean -j1 -M8192`): 2,400 seconds of wall time, at most 59.8 seconds and 4.9 GB per
module. The 1,410 previously released dependencies were reused from that build. The [focused
certificate](results/higher-dimensional-lqg-metric/Check.lean) was compiled afresh against the new
modules and **passed**. It restates the eleven theorems verbatim and checks that the frozen
declarations prove them, derives that their hypotheses can be met in dimension three, prints the
main frozen definitions, and checks the literature inputs and the section-level results. It rejects
`sorry` and audits **37,667 project declarations and 121,818 reachable declarations**, with only
`propext`, `Classical.choice` and `Quot.sound`. See the [machine-readable
record](results/higher-dimensional-lqg-metric/verification.json). A copy of the combined certificate
without the imports and checks of the five libraries that the development workspace does not build
(MeshOnly, BouRabeeGwynne, ReflectedWalk, ReflectedGMS and MeshRates) also compiled, including the
new section and the extended whole-declaration audit (89,127 project declarations, standard axioms
only). These are incremental checks; the public workflow performs the fresh rebuild of all 8,206
modules and the combined certificate.

The public workflow now performs the fresh rebuild in two consecutive jobs: the first compiles modules
for at most 170 minutes and passes its output to the second (`scripts/verify.py --stop-after-minutes
170`, then `--resume`), which compiles the rest and the combined certificate. Both jobs compile from
source within the same run; nothing is reused from outside it.

To reproduce:

```sh
lake exe cache get
lake build HigherDimLQGMetric.Frozen.Theorem12 HigherDimLQGMetric.Frozen.Theorem14
lake env lean results/higher-dimensional-lqg-metric/Check.lean
lake env leanchecker --fresh HigherDimLQGMetric.Frozen.Theorem12
```

## Higher-dimensional LQG continuity (2026-10-22)

The new entrypoints are the five frozen theorem modules `HigherDimLQGContinuity.Frozen.Theorem11Metric`,
`Theorem11`, `Theorem11Xi`, `Prop18` and `MedianOneStrongExists`.
`HigherDimLQGContinuity.theorem11_metric` is Theorem 1.1 of the source paper; the [result
guide](results/higher-dimensional-lqg-continuity/) describes the other four. Their import closure has
3,339 local modules: 454 HigherDimLQGContinuity, 1,300 HigherDimLQGMetric, 734 QuantumZipper, 667
LQGMetric, 97 HigherDimLFPP, 49 GaussianLQG and 38 LQGDimension. Of these, 2,884 were already released
and are byte-identical, so the export adds 455 files without changing any previously released proof
module; besides the HigherDimLQGContinuity modules it adds `HigherDimLQGMetric/Sec4/Bridge.lean`, a
development module of an earlier library that its release did not need. All new files are copied
byte-for-byte from source commit `e673af9df85cce0c4a373317a508da7bc93dd62a`, the release commit; the last
three frozen theorems were sealed in `7ed6a9d94`, and the exported files are the same at both commits.
Lean and all dependency revisions match the existing release.

In the development workspace, `lake env leanchecker --fresh HigherDimLQGContinuity` re-checked, in a
fresh environment, every declaration in the import closure of the development root module
`HigherDimLQGContinuity`, Mathlib included. That root module imports the five frozen theorem modules and
is not part of this snapshot. The replay **exited with code 0**, with no errors, on 22 October 2026
(11:24–11:33 CEST, 8 min 34 s), on the Lean sources of commit `e673af9df`. This is an upstream
verification report, distinct from a check of the exported snapshot.

The public source scan passed for all 8,661 files. All 3,339 closure files, and the 4,216 further
files in the closure of the partial certificate below, were checked byte-for-byte against the
sources of the development build, whose compiled modules Lake reported up to date. The 455 new
modules were then **compiled afresh from the exported files**, with the verifier's per-module
settings (`lean -j1 -M8192`): 1,092 seconds of wall time, at most 16.1 seconds and 5.2 GB per
module. The 2,884 previously released dependencies were reused from that build. The [focused
certificate](results/higher-dimensional-lqg-continuity/Check.lean) was compiled afresh against the
new modules and **passed**. It restates the five theorems verbatim and checks that the frozen
declarations prove them, derives that the hypotheses of the version clause of Theorem 1.1 can be met
in dimension three, prints the frozen definitions, and checks the section-level results. It rejects
`sorry` and audits **46,485 project declarations and 131,575 reachable declarations**, with only
`propext`, `Classical.choice` and `Quot.sound`. See the [machine-readable
record](results/higher-dimensional-lqg-continuity/verification.json). A copy of the combined
certificate without the imports and checks of the five libraries that the development workspace does
not build (MeshOnly, BouRabeeGwynne, ReflectedWalk, ReflectedGMS and MeshRates) also compiled,
including the new section and the extended whole-declaration audit (95,495 project declarations,
standard axioms only). These are incremental checks; the public workflow performs the fresh rebuild
of all 8,661 modules and the combined certificate.

The public verifier now compiles the combined certificate, which runs alone after all modules, with a
memory limit of 12,288 MB (`-M12288`) instead of 8,192 MB; every module is still compiled with `-M8192`.

To reproduce:

```sh
lake exe cache get
lake build HigherDimLQGContinuity.Frozen.Theorem11Metric
lake env lean results/higher-dimensional-lqg-continuity/Check.lean
lake env leanchecker --fresh HigherDimLQGContinuity.Frozen.Theorem11Metric
```

## Elementary SLE₈ continuity (2026-11-13)

The new entrypoint is the frozen theorem module `InteractingSLE.Frozen.SLE8.ContinuousTrace`;
`InteractingSLE.SLE8.ae_exists_continuous_trace` is Theorem 1.1 of the note (see the [result
guide](results/elementary-sle8-continuity/)). Its import closure has 197 local modules: 29 InteractingSLE, 5 MathFin,
25 BrownianMotion, 129 QuantumZipper and 9 LQGDimension. The 138 QuantumZipper and LQGDimension modules were already
released and are byte-identical, so the export adds 59 files without changing any previously released proof module.
All new files are copied byte-for-byte from source commit `05c010b59c39acb1122b8813b2e80044f253772d`. `MathFin` and
`BrownianMotion` are third-party Apache-2.0 libraries ported to this toolchain; their licenses and the list of
modifications are in [`vendor/NOTICE.md`](vendor/NOTICE.md). Lean and all dependency revisions match the existing
release.

The vendored `BrownianMotion` modules declare the same names as the older copy in `BouRabeeGwynne/Upstream/BrownianMotion`,
so the two libraries cannot be imported into one environment. The theorem is therefore not imported by
`Certificate.lean`; `scripts/verify.py` instead compiles the [focused
certificate](results/elementary-sle8-continuity/Check.lean) after all modules and before `Certificate.lean`, and
requires its whole-declaration audit (`ELEMENTARY_SLE8_AUDIT`, over every declaration of the InteractingSLE, MathFin,
BrownianMotion, QuantumZipper and LQGDimension modules) to finish.

Before export, the theorem was sealed with two keys; the independent seal audit replayed the frozen module and its 31
project modules in the kernel. On the staged tree, the public source scan passed for all 12,673 files; the 59 new
modules were compiled afresh from the exported files with the verifier's per-module settings (`lean -j1 -M8192`), one
process, against the byte-identical released dependencies (194 seconds of wall time, at most 15.6 seconds and 3.9 GB
per module); the focused certificate then compiled and **passed**: 14 axiom reports and the audit of 5,914 project
declarations (86,449 reachable declarations), with only `propext`, `Classical.choice` and `Quot.sound`. These are
incremental checks; the public workflow performs the fresh rebuild of all 12,673 modules, the focused certificates and
the combined certificate.

To reproduce:

```sh
lake exe cache get
lake build InteractingSLE.Frozen.SLE8.ContinuousTrace
lake env lean results/elementary-sle8-continuity/Check.lean
lake env leanchecker --fresh InteractingSLE.Frozen.SLE8.ContinuousTrace
```

## Imaginary geometry I (2026-11-15)

The new entry points are the 113 frozen anchor modules `InteractingSLE.Frozen.Spec.*`: 17 theorems (Theorems 1.1–1.5,
2.2, 2.4 and 2.6 of Miller–Sheffield, *Imaginary geometry I: interacting SLEs*, and four companions) and the 96
definitions their statements use (see the [result guide](results/imaginary-geometry-i/)). Their import closure has
8,584 local modules — 8,470 `InteractingSLE`, 67 `MathFin` and 47 `BrownianMotion` — of which 59 (the SLE₈ release)
were already public and are unchanged, so the export adds 8,525 files. The closure also imports 2,458 released modules,
unchanged: 2,059 `QuantumZipper`, 324 `LQGMetric`, 34 `SupercriticalConformalCovariance`, 23 `LQGDimension`,
17 `SmallGammaGeodesics` and 1 `GaussianLQG`. All new files are copied byte-for-byte from source commit
`616603f37b7910dec390917372e2347e8c744e93`. In the development tree, 32 of the 34 `SupercriticalConformalCovariance`
files differ from their released copies only in comments, so the released copies are used. Lean and all dependency
revisions match the existing release.

For the same reason as the SLE₈ theorem (the vendored `BrownianMotion` names), the theorems are not imported by
`Certificate.lean`. `scripts/verify.py` instead compiles the [focused certificate](results/imaginary-geometry-i/Check.lean)
after the SLE₈ certificate and before `Certificate.lean`, with the certificate's memory limit (`-M12288`). It requires the
certificate's whole-declaration audit (`IMAGINARY_GEOMETRY_I_AUDIT`) to finish. That audit runs over every declaration
of the `InteractingSLE`, `MathFin`, `BrownianMotion`, `QuantumZipper`, `LQGMetric`, `LQGDimension`,
`SupercriticalConformalCovariance`, `SmallGammaGeodesics` and `GaussianLQG` modules.

**Verifier and workflow changes in this release:**
- The workflow compiles the closure in five chained jobs of at most 270 minutes each (the first stops after 230),
  before the verifying job. Each job resumes the previous job's partial build.
- A module that stops at the per-module memory limit (`-M8192`) is compiled once more, alone, with `-M12288`.
- A module now has 1800 seconds instead of 900.

The verifying job of the three previous pushes failed. In each, one module, compiled in earlier passing runs, stopped
at the memory limit (`SupercriticalLFPPAS.Implementation.JointHeatVersion` twice, then
`SupercriticalLQGUniqueness.B2.Final.Assembly6`). The retry addresses this. No released proof changed.

**Checks.**
- **Seals:** each theorem was sealed. Only its frozen body changed, to `by exact` its provider. Each seal passed the frozen-anchor checker, an unchanged statement hash, `#print axioms` and a kernel replay of the anchor modules.
- **Second keys:** independent seal audits gave all 17 theorems their second keys. Those for Theorems 1.4, 2.4 and 2.6 (`AUD-SEAL-T14`, `AUD-SEAL-T2426`) came after the first publication of this release; no proof or statement changed.
- **Source scan:** on the staged tree, the public source scan passed for all 21,198 files.
- **Fresh compile:** all 8,618 modules (the 8,584 of the closure and the 34 `SupercriticalConformalCovariance` modules) were compiled afresh from the exported files with `lean -j1 -M8192`. The compile took 57 minutes of wall time on up to 10 processes, with no errors and no `sorry`; the slowest module took 77 seconds and the largest used 7.4 GB.
- **Focused certificate:** compiled against those fresh files and **passed**. Each of its 17 axiom reports lists only `propext`, `Classical.choice` and `Quot.sound`. Its audit covered 149,042 project declarations and reached 245,033 declarations, with the same three axioms only.
- **Replay from an empty environment:** `leanchecker --fresh` of a root module importing all 114 frozen modules passed in 22.5 minutes, with at most 9.1 GB. This replays the whole import closure in the kernel from an empty environment, Mathlib included.
- **Per-module replay:** each of the 8,618 compiled modules was replayed exactly, on its own, against the environment of its imports. All passed.
- **Public workflow:** it performs the fresh rebuild of all 21,198 modules, the three focused certificates and the combined certificate.

To reproduce:

```sh
lake exe cache get
lake build $(sed -n 's/^import //p' results/imaginary-geometry-i/Check.lean | grep -v '^Mathlib')
lake env lean results/imaginary-geometry-i/Check.lean
python3 -I scripts/verify.py --scan-only
```

## Imaginary geometry I: response to the external audit (2026-11-15)

**What prompted it.** An independent audit of the first publication (commit `94b0484`) raised six items. Its findings
and the answers are in the [audit response](results/imaginary-geometry-i/AUDIT-RESPONSE.md).

**What was added.** 26 new files, copied byte-for-byte from source commit
`c7b7283b037e7b46155232103ea03c72ba22f4bb`:
- four new frozen theorem anchors, sealed with two keys:
  - `IsFlowLine.merges_of_contact` (Theorem 1.5 (ii) at every contact);
  - `IsFlowLine.crosses_of_lt_of_contact` (Theorem 1.5 (iii) at every available contact, with no common outgoing arc);
  - `exists_strongMarkovKernel_isIntegratedSLEEvolution` (Theorem 2.2's Markov sentence);
  - `IsCenteredCounterflowDriver.boundaryWalks_outerBoundaries` (Theorem 1.4's "left and right boundaries");
- their four providers;
- 18 proof modules under `InteractingSLE/Spec/AuditFix/`, which also contain the supplementary theorems.

The new files import only modules that were already released. The manifest gains ten roots. No previously released
file changed.

**Checks.**
- **Statement audits:** AUD-AF-T15, AUD-AF-T14 and AUD-AF-T22, with no failures.
- **Seals:** frozen-anchor checker OK; the second-key seal audit AUD-SEAL-AF passed for all four anchors.
- **Seal-closure check:** `SEAL_CLOSURE_OK roots=68`, now including Theorems 2.4, 2.6 and the new anchors. A first
  run failed on a misnamed root and on a named corollary of the already closed Theorems 1.2–1.3, which the tool's
  circularity test counts as a proof of them. The root was renamed and the corollary taken from an existing closed
  theorem instead; the rerun passed.
- **Source scan:** passed for all 21,224 files.
- **Fresh compile and replay:** the 26 new modules compiled afresh from the exported files with `lean -j1 -M8192` (no
  errors, no `sorry`, at most 7.4 GB) and were replayed exactly in the kernel.
- **Focused certificate:** compiled against the fresh build and passed. All 42 axiom reports (the 21 frozen theorems
  and 21 supplementary theorems) list only `propext`, `Classical.choice` and `Quot.sound`. Its audit covered 149,327
  project declarations, with 245,319 reachable.

## Imaginary geometry I: the critical-angle clauses at every contact (2026-11-16)

**What prompted it.** The audit response of 2026-11-15 left one item open and disclosed: Theorem 1.5's critical-angle
non-intersection clauses were proved only for contacts in the open half-plane. This update proves them at every contact
of the closed paths, real points and terminal values included.

**What was added.** 59 new files, copied byte-for-byte from source commit `3874e7619ad209a4a6f1c8e93edb0bf0cea94eb8`:
- two new frozen theorem anchors, sealed with two keys:
  - `IsFlowLine.start_or_terminal_of_contact_of_critical` (Theorem 1.5 (i), critical angles, at every contact);
  - `IsFlowLine.first_or_terminal_of_contact_of_critical` (Theorem 1.5 (iii), critical angles, at every contact);
- their two providers;
- 55 proof modules under `InteractingSLE/Spec/RealContact/`.

Each statement allows one forced exception: a point where both paths end ([errata A9](results/imaginary-geometry-i/ERRATA.md)).
The new files import only released modules, all 6,759 of which are byte-identical to the released copies. The manifest
gains three roots. No previously released file changed.

**Checks.**
- **Statement audit:** AUD-RC-STMT, PASS-WITH-NOTES for both statements; it corrected the arithmetic of the worked
  example (errata A9).
- **Seals:** frozen-anchor checker OK; the second-key seal audit AUD-SEAL-RC passed for both anchors.
- **Seal-closure check:** `SEAL_CLOSURE_OK roots=76`; the eight new roots show no R48, R77 or R105 violation. The
  proof uses the closed Theorem 1.3 and Lemma 7.5, and none of it is an input of Theorems 1.2–1.3.
- **Source scan:** passed for all 21,283 files.
- **Fresh compile and replay:** the 59 new modules compiled afresh from the exported files with `lean -j1 -M8192` (no
  errors, no `sorry`, at most 7.0 GB) and were replayed exactly in the kernel (59 of 59).
- **Focused certificate:** compiled against the fresh build and passed. All 50 axiom reports (the 23 frozen theorems
  and 27 supplementary theorems) list only `propext`, `Classical.choice` and `Quot.sound`. Its audit covered 149,983
  project declarations, with 245,979 reachable.

## Imaginary geometry I: the light cone for prescribed switching times (2026-11-16)

**What prompted it.** A second independent assessment (see the
[audit response](results/imaginary-geometry-i/AUDIT-RESPONSE.md#second-assessment-16-november-2026)) named one
remaining weakening of an advertised main statement. The light-cone theorem asserted its identity only for some
deterministic countable dense set of switching times, chosen after the law, where the paper uses the positive
rationals.

**What was added.** Six new files, copied byte-for-byte from source commit `179cf9717daebf61fe002af037fa1ab0cbec2fbe`:
- one new frozen theorem anchor, sealed with two keys:
  `IsCenteredCounterflowDriver.completedRange_eq_closure_lightCone_of_schedule` (the identity for every prescribed
  countable dense set of switching times);
- its provider;
- four proof modules under `InteractingSLE/Spec/LightConeAllQ/`.

The new files import only released modules, all byte-identical to the released copies. The manifest gains two roots.
No previously released Lean file changed.

**Documentation changes in the same commit.**
- [The formal target in one page](results/imaginary-geometry-i/STATEMENTS.md), which is new.
- Errata A1 and A8 qualified.
- The guide's note 21 corrected, and the frozen statements of the anchors added on 16 November.

**Checks.**
- **Statement audit:** AUD-LC-STMT, PASS-WITH-NOTES. It includes a Lean proof that the new statement implies the
  original one.
- **Seals:** the frozen-anchor checker passed; the second-key seal audit AUD-SEAL-LC passed.
- **Seal-closure check:** `SEAL_CLOSURE_OK roots=80`; the four new roots show no R48, R77 or R105 violation.
- **Source scan:** passed for all 21,289 files.
- **Fresh compile and replay:** the six new modules compiled afresh from the exported files with `lean -j1 -M8192`
  (no errors, no `sorry`, at most 7.3 GB) and were replayed exactly in the kernel (6 of 6).
- **Focused certificate:** compiled against the fresh build and passed. All 53 axiom reports (the 24 frozen theorems
  and 29 supplementary theorems) list only `propext`, `Classical.choice` and `Quot.sound`. Its audit covered 150,022
  project declarations, with 246,018 reachable.
- **Public workflow:** the full run for the first publication of this release passed (`bcee07e`, run 43738522513: five
  build parts and the verification job).

## Five libraries: Liouville Brownian motion, GMC-sampled tilings, parameterized walk, conformal dimension and Minkowski content (2026-12-11)

**What was added.** The complete libraries of five formalizations, each with its guide:
- `LBMHigherDim`: Bertacco–Gwynne, *Liouville Brownian motion and quantum cones in dimension d > 2* ([guide](results/liouville-brownian-motion/));
- `GMCTilings`: *Quenched convergence of GMC-sampled tilings in every dimension d ≥ 3* ([guide](results/gmc-sampled-tilings-quenched-convergence/));
- `ParameterizedWalk` and `ParameterizedWalkGMC`: every numbered entry of *Parameterized random walk reflected off of
  infinity on orthogonal tilings converges to time-changed Brownian motion*; claim (i) of Remark 6.3 is stated and not
  proved ([guide](results/parameterized-walk/));
- `ConformalDimension`: *Conformal dimension of subcritical and critical exponential metrics*, **subcritical case only**
  ([guide](results/conformal-dimension-exponential-metrics/));
- `MinkowskiContent`: *Almost sure Minkowski content for subcritical and critical exponential metrics in every dimension*,
  **subcritical case only** ([guide](results/minkowski-content/)).

The guides of the first two results, and the [odd-dimensional coverage note](results/odd-dimensional-fields-and-quantum-cones/),
were published on 12 November 2026 without code; their code is now included.

The new roots are `LBMHigherDim`, `GMCTilings`, `ParameterizedWalk`, `ParameterizedWalkGMC` (the library root modules)
and `ConformalDimension.AllTargets`, `MinkowskiContent.AllTargets` (each imports its library root and the sealed
theorems). Their import closure has 7,029 local modules. Of these, 5,176 were already released and are byte-identical
(2,362 `LQGMetric`, 1,295 `HigherDimLQGMetric`, 931 `QuantumZipper`, 319 `BouRabeeGwynne`, 107 `LQGDimension`, 97
`HigherDimLFPP`, 31 `ReflectedWalk`, 17 `HigherDimLQGContinuity`, 16 `GaussianLQG`, 1 `InteractingSLE`), so the export
adds 1,853 files without changing any previously released file. Every library is complete: each tracked Lean file of
the five development libraries is in the closure. The new files are copied byte-for-byte from these source commits:

| Source commit | New modules | Scope |
| --- | ---: | --- |
| `1cb4634e2dcac58efac38676d7ab219171cbc92a` | 659 | `LBMHigherDim` |
| `8171c0334275d934349ce0ebe682c10ea8ec169b` | 388 | `GMCTilings` |
| `7a408723739c72ec8d9d40ae59fd090fcca6edc6` | 413 | 402 `ParameterizedWalk`, 11 `ParameterizedWalkGMC` |
| `a8909e9d3d04b9dcbf2b94f236e54f195174e5e4` | 210 | `ConformalDimension` |
| `5abab97558ec6bcb79efad71b6e7396a8696d39b` | 156 | `MinkowskiContent` |
| `b1e0f71989cc08f5057fffea7c386e11a8752b80` | 25 | 18 `BouRabeeGwynne` and 7 `ReflectedWalk` modules, including the library root modules `BouRabeeGwynne` and `ReflectedWalk`, which `ParameterizedWalk` imports |
| `945f42c64f6cd37fb42930a6d9ae825ffdf11228` | 1 | `HigherDimLQGMetric.LGF.GramLaw` |
| `6ed64ddc8dbcbefb3dcbfcb00ef90fb6c77b4ce1` | 1 | `InteractingSLE.Spec.Sec7.ContinuityReferences` |

`a8909e9d3` differs from the sealed and replayed conformal-dimension commit `93c9be3a9` only in the module docs of the
four files `ConformalDimension/Inputs/Dim2/{Around,Grid,Proper,SetDist}.lean`, which named a folder of the development
repository; no declaration, proof, import or line count changed. Lean and all dependency revisions match the existing
release. The manifest gains six roots.

The new modules do not import the vendored `BrownianMotion` library, so there is no clash with
`BouRabeeGwynne/Upstream/BrownianMotion`. The theorems are not imported by `Certificate.lean`; `scripts/verify.py`
compiles one focused certificate per result after the Imaginary Geometry I certificate and before `Certificate.lean`,
each with the certificate memory limit (`-M12288`) and 3600 seconds, and requires its whole-declaration audit to finish
(`RELEASE_AUDITS` in the script). The workflow is unchanged.

**Checks before export (development records).**
- **Seals.** Every frozen theorem of the five libraries is sealed (its body is `by exact` its provider; statement hash
  unchanged; `propext`, `Classical.choice`, `Quot.sound` only), with an independent second key for the conformal
  dimension and Minkowski content theorems.
- **Kernel replays from an empty environment**, each on the Lean sources exported here:
  `lake env leanchecker --fresh LBMHigherDim` (exit 0, 17 min 47 s); `lake env leanchecker --fresh GMCTilings` (exit 0,
  19 min); `lake env leanchecker --fresh ParameterizedWalkGMC`, whose root imports `ParameterizedWalk` (exit 0, 18 min
  49 s); `lake env leanchecker --fresh ConformalDimension.AllTargets` (exit 0, 24 min);
  `lake env leanchecker --fresh MinkowskiContent.AllTargets` (exit 0, 31 min). These are upstream verification reports,
  distinct from a check of the exported snapshot.

**Checks on the staged tree.**
- **Source scan:** passed for all 23,142 files.
- **Fresh compile:** the 1,853 new modules were compiled afresh from the exported files with the verifier's per-module
  settings (`lean -j1 -M8192`), against the 5,176 byte-identical released dependencies built in the development
  workspaces: no errors, no `sorry`, no retry at `-M12288`; 7,211 seconds of compile time in total, at most 31.3 seconds
  per module.
- **Focused certificates:** the six new or updated certificates were compiled against that fresh build and **passed**.
  All 157 axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The whole-declaration audits covered:
  Liouville Brownian motion 35,308 project declarations (127,112 reachable); GMC-sampled tilings 24,634 (112,451);
  parameterized walk 40,909 (133,854); conformal dimension 86,120 (181,392); Minkowski content 49,201 (141,161); each
  with the three standard axioms only. The two inspection files of the Liouville Brownian motion guide also compiled.
- **Public workflow:** it performs the fresh rebuild of all 23,142 modules, the nine focused certificates and the combined
  certificate.

To reproduce one result, for example the conformal dimension theorems:

```sh
lake exe cache get
lake build ConformalDimension.AllTargets
lake env lean results/conformal-dimension-exponential-metrics/Check.lean
lake env leanchecker --fresh ConformalDimension.AllTargets
```

## Existence and uniqueness of positive-Q log-correlated metrics in dimension d ≥ 3 (2026-12-11)

**What was added.** `PositiveQMetric`: Theorem 1.2 of *Existence and uniqueness of positive-Q log-correlated metrics in
dimension d ≥ 3* **in full**, for every d ≥ 3, every ξ > 0 and every fixed mollifier, under the paper's single hypothesis
Q(ξ) > 0 and with no other assumptions, and the finiteness of the upper exponent for every parameter
([guide](results/positive-q-metric/), with the [list of the paper's gaps and imprecisions](results/positive-q-metric/PAPER-FLAWS.md)).

The new root is `PositiveQMetric`, a library root written for this release that imports the four frozen modules
(`Frozen.UpperExponent`, `Frozen.IsStrongAssignment`, `Frozen.UpperExponentFinite`, `Frozen.Theorem12`). Its import
closure has 7,098 local modules. Of these, 5,003 were already released (1,344 `LQGMetric`, 981 `HigherDimLQGMetric`,
778 `SupercriticalLQGUniqueness` with 6 `SLU*`/`BR1Bridges`/`NV1Evidence` roots, 746 `QuantumZipper`, 262
`ParameterizedWalk`, 250 `LBMHigherDim`, 148 `GMCTilings`, 144 `BouRabeeGwynne`, 107 `LQGDimension`, 104 `HigherDimLFPP`,
32 `GaussianLQG`, 31 `ReflectedWalk`, 29 `ConformalDimension`, 16 `SupercriticalConformalCovariance`, 14
`HigherDimLQGContinuity`, 9 `MinkowskiContent`, 1 `InteractingSLE`, 1 `SmallGammaGeodesics`) and are unchanged, so the
export adds 2,095 files without changing any previously released file. The 2,094 library files are copied byte-for-byte
from source commit `cef45748405ac530e2c387acd5ec669c95224b2c` (the seal commit; every closure file is identical at the
proof commit `ef3a0e5f7`). The development's superseded routes, which the final theorem does not use, are not included.

Against the development build, 4,254 of the 5,003 released dependencies are byte-identical. The other 749 are the
comment-edited releases of earlier exports (731 `SupercriticalLQGUniqueness` and its root modules, 15
`SupercriticalConformalCovariance`, 3 `ConformalDimension`). With comments removed they are token-identical, except that
two released files rename an auxiliary theorem that no module of the closure uses. No vendored `BrownianMotion` module
is in the closure. Lean and all dependency revisions match the existing release. The lakefile gains `lean_lib
PositiveQMetric`, the manifest one root. `scripts/verify.py` compiles the focused certificate
`results/positive-q-metric/Check.lean` after the existing ones (`RELEASE_AUDITS`), with the certificate memory limit
(`-M12288`), and requires its whole-declaration audit to finish. As in the previous release, the theorems are not imported
by `Certificate.lean`: with `PositiveQMetric.Frozen.Theorem12` imported, the combined certificate exceeds that limit
(measured: 12.6 GB and an abort, against 11.9 GB without it). The workflow gains a sixth chained build job of the same
form (at most 270 minutes), for the about 2,100 added modules.

**Checks before export (development records).**
- **Seals.** Both frozen theorems are sealed with two keys: only the body changed (`by exact` the provider), the
  statement hash is unchanged, `propext`, `Classical.choice`, `Quot.sound` only; independent second-key audits of the
  route and of the seal's mechanics.
- **Kernel replays from an empty environment**, on the Lean sources exported here:
  `lake env leanchecker --fresh PositiveQMetric.Frozen.UpperExponentFinite` (exit 0, 26 min, 10 December 2026);
  `lake env leanchecker --fresh PositiveQMetric.Frozen.Theorem12` (exit 0, 34 min, 11 December 2026).

**Checks on the staged tree.**
- **Source scan:** passed for all 25,237 files (`scripts/verify.py --scan-only`).
- **Fresh compile:** in a fresh clone of the staged tree, the whole import closure of `PositiveQMetric` (7,098 modules) was
  compiled from the exported files. 4,282 modules were compiled by `lake build`, the rest with the verifier's per-module
  command (`lean -j1 -M8192`, and `-M12288` alone for a module that stops at that limit). No errors, no `sorry`.
  101 `PositiveQMetric` modules stopped at `-M8192` and compiled on the retry at `-M12288`. To save time, the last 243 were
  compiled directly at `-M12288`. The peak was 9.8 GB (`PositiveQMetric.S18.C7Rev4`, 57 seconds).
- **Focused certificate:** `results/positive-q-metric/Check.lean`, compiled at `-M12288` against that build, **passed**.
  Both axiom reports (`theorem12`, `upperExponent_finite`) list only `propext`, `Classical.choice` and `Quot.sound`. The
  whole-declaration audit covered 113,841 project declarations (214,654 reachable), with the three standard axioms only.
  Peak memory was 10.7 GB.
- **Combined certificate:** the rest of the import closure of `Certificate.lean` (8,311 more modules) was compiled the same
  way, and the unchanged `Certificate.lean` passed at `-M12288`: 107 axiom reports, all standard, and its whole-declaration
  audit covered 152,953 declarations (256,524 reachable). Peak memory was 11.9 GB.
- **Public workflow:** it performs the fresh rebuild of all 25,237 modules, the ten focused certificates and the combined
  certificate. The new library adds about 2,100 modules, of which about a hundred need the alone retry at `-M12288`.

To reproduce:

```sh
lake exe cache get
lake build PositiveQMetric
lake env lean results/positive-q-metric/Check.lean
lake env leanchecker --fresh PositiveQMetric.Frozen.Theorem12
```

## Small-parameter exponential metrics in every dimension d ≥ 2 (2026-12-13)

**What was added.** `SmallParameterAllDim`: Theorems 1.1 and 1.2 and Corollary 8.2 of *Almost sure and L<sup>p</sup>
first-order fluctuations of exponential metrics in every dimension* and Theorems A, B and C of *The transverse scale of
small-parameter exponential geodesics*, **in full**, for every d ≥ 2, with no assumptions
([guide](results/small-parameter-every-dimension/), with the
[list of the papers' gaps and imprecisions](results/small-parameter-every-dimension/PAPER-FLAWS.md)).

The new root is `SmallParameterAllDim`, a library root written for this release that imports the 97 frozen modules of
`SmallParameterAllDim/Frozen/` (76 theorems and 21 definitions). Its import closure has 5,842 local modules. Of these,
5,505 were already released (2,362 `LQGMetric`, 1,302 `HigherDimLQGMetric`, 931 `QuantumZipper`, 434
`HigherDimLQGContinuity`, 169 `GaussianLQG`, 110 `LQGDimension`, 97 `HigherDimLFPP`, 78 `SmallGammaGeodesics`, 21
`ConformalDimension`, 1 `PositiveQMetric`) and are unchanged, so the export adds 337 files without changing any
previously released file. The 336 library files are copied byte-for-byte from source commit
`6aff6072950b85de21ecfc780c6cfe3aa7c3d0a4` (the commit of the final kernel replay). The development's unused routes,
which no frozen module imports, are not included.

Against the development build, 5,504 of the 5,505 released dependencies are byte-identical. The other,
`ConformalDimension.Inputs.Dim2.Proper`, differs in one comment line and is token-identical with comments removed. No
vendored `BrownianMotion` module is in the closure. Lean and all dependency revisions match the existing release. The
lakefile gains `lean_lib SmallParameterAllDim`, the manifest one root. `scripts/verify.py` compiles the focused
certificate `results/small-parameter-every-dimension/Check.lean` after the existing ones (`RELEASE_AUDITS`), with the
certificate memory limit (`-M12288`), and requires its whole-declaration audit to finish. As in the previous releases,
the theorems are not imported by `Certificate.lean`, which is unchanged. The workflow is not changed: the added
modules fit in the remaining capacity of its six chained build jobs (see below).

**Checks before export (development records).**
- **Frozen statements.** F's statements were audited against the paper by two independent audits and a confirmation,
  G's likewise; all 97 were frozen on 12 December 2026. A guard checked at every later step that no frozen statement and
  none of the 67 pinned inputs changed.
- **Seals.** All 76 frozen theorems are sealed with two keys: only the body changed (`by exact` the provider), the
  statement hash is unchanged, `propext`, `Classical.choice`, `Quot.sound` only; independent second-key audits of the
  route and of the seal's mechanics, in five batches.
- **Kernel replay from an empty environment**, on the Lean sources exported here:
  `lake env leanchecker --fresh SmallParameterAllDim.FrozenAll`, a development module importing exactly the 97 frozen
  modules, the same imports as the release root (exit 0, 47 min, 12 December 2026).

**Checks on the staged tree.**
- **Source scan:** passed for all 25,574 files (`scripts/verify.py --scan-only`).
- **Fresh compile:** in the staged clone, the whole import closure of `SmallParameterAllDim` (5,842 modules) was compiled
  from the exported files with the verifier's per-module command (`lean -j1 -M8192`, and `-M12288` alone for a module
  that stops at that limit), without lake. No errors, no `sorry`. No module stopped at `-M8192`, so none needed the
  retry at `-M12288`. The peak was 7.8 GB (`LQGMetric.Papers.CONF.S3D114T3`, 118 seconds); among the new modules
  6.1 GB (`SmallParameterAllDim.G.Path.Lemma81`, 79 seconds). The 5,842 modules took 8.7 compiler-hours (68 minutes on
  eight cores), the 337 new ones 62 compiler-minutes.
- **Focused certificate:** `results/small-parameter-every-dimension/Check.lean`, compiled at `-M12288` against that
  build, **passed**. All 76 axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The
  whole-declaration audit covered 81,131 project declarations (168,950 reachable), with the three standard axioms only.
  Peak memory was 6.7 GB (39 seconds).
- **Combined certificate:** `Certificate.lean` and every module of its import closure are byte-identical to the previous
  release, on whose staged tree it passed at `-M12288`; no `SmallParameterAllDim` module is in that closure. It was not
  compiled again here.
- **Public workflow:** it performs the fresh rebuild of all 25,574 modules, the eleven focused certificates and the
  combined certificate. The new library adds 337 modules, about one compiler-hour (an estimated half hour on the two
  CI compilers), none of which needs the alone retry. The last full run compiled all 25,237 previous modules within the
  first four of the six build jobs (the fourth needed 137 of its 270 minutes), so six build jobs remain enough.

To reproduce:

```sh
lake exe cache get
lake build SmallParameterAllDim
lake env lean results/small-parameter-every-dimension/Check.lean
lake env leanchecker --fresh SmallParameterAllDim
```

## Critical case γ = √(2d): conformal dimension and Minkowski content (2026-12-13)

**What was added.** `CriticalCase`: Theorem 1.2 of *Conformal dimension of subcritical and critical exponential metrics*
and Theorem 1.1 of *Almost sure Minkowski content for subcritical and critical exponential metrics in every dimension*,
at the critical value γ = √(2d), for every d ≥ 2 and every ξ > 0 (now documented in the guides of the two papers,
[conformal dimension](results/conformal-dimension-exponential-metrics/) and [Minkowski content](results/minkowski-content/),
each with its paper's list of gaps and imprecisions at criticality, `PAPER-FLAWS.md`; see the next section). **Both
theorems are conditional on the existence of a continuous critical metric, which is not constructed in Lean**: they are
proved for every metric with `IsStrongExpMetric d ξ (√(2d))`, and without such a metric they are vacuous (the guides'
non-vacuity sections). Apart from this hypothesis they assume nothing.

The new root is `CriticalCase`, a library root written for this release that imports the two frozen modules
`CriticalCase.Frozen.MK.Theorem11Crit` and `CriticalCase.Frozen.CD.Theorem12Crit`. Its import closure has 2,666 local
modules besides the root. Of these, 2,516 were already released (472 `HigherDimLQGMetric`, 470 `LQGMetric`, 312
`LBMHigherDim`, 263 `ParameterizedWalk`, 227 `GMCTilings`, 178 `ConformalDimension`, 149 `QuantumZipper`, 144
`BouRabeeGwynne`, 134 `MinkowskiContent`, 78 `HigherDimLFPP`, 31 `ReflectedWalk`, 27 `LQGDimension`, 15 `GaussianLQG`,
10 `HigherDimLQGContinuity`, 6 `InteractingSLE`) and are unchanged, so the export adds 151 files without changing any
previously released Lean file. The 150 library files are copied byte-for-byte from source commit
`cd70979aca55623771ce4ca05de94be28eebe560` (the commit of the CD kernel replay). The 63 of them in the closure of the MK
theorem are byte-identical at `943237b28dba639c061e133b1be282fc747aa167`, the commit of the MK kernel replay. The
development's unused routes, which neither frozen module imports, are not included. No `PositiveQMetric` module is in
the closure.

Against the development build, 2,512 of the 2,516 released dependencies are byte-identical. The other four,
`ConformalDimension.Inputs.Dim2.{Around, SetDist, Grid, Proper}`, differ in one comment line each (from an earlier
release) and are token-identical with comments removed. Lean and all dependency revisions match the existing release.
The lakefile gains `lean_lib CriticalCase`, the manifest one root. `scripts/verify.py` compiled a separate focused
certificate for the critical case after the existing ones (`RELEASE_AUDITS`), with the certificate memory limit
(`-M12288`), and required its whole-declaration audit to finish; since the merge of the next section, the two theorems
are checked by the focused certificates of the two papers' guides instead. As in the previous releases, the theorems are not
imported by `Certificate.lean`, which is unchanged. The workflow is not changed: the added modules fit in the remaining
capacity of its six chained build jobs (see below).

**Checks before export (development records).**
- **Frozen statements.** Each statement was audited against its paper by two independent statement audits; the author
  approved the exact Lean code on 12 December 2026, and both were frozen with 65 pinned inputs. A guard checked at every
  later step that neither frozen statement nor any pinned input changed.
- **Seals.** Both theorems are sealed with two keys: only the body changed (`by exact` the provider), the statement hash
  is unchanged, `propext`, `Classical.choice`, `Quot.sound` only; an independent second-key audit of the route and of the
  seal's mechanics for each.
- **Kernel replay from an empty environment**, on the Lean sources exported here:
  `lake env leanchecker --fresh CriticalCase.Frozen.MK.Theorem11Crit` (exit 0, 35 min) and
  `lake env leanchecker --fresh CriticalCase.Frozen.CD.Theorem12Crit` (exit 0, 19 min), 13 December 2026.

**Checks on the staged tree.**
- **Source scan:** passed for all 25,725 files (`scripts/verify.py --scan-only`).
- **Fresh compile:** in the staged clone, the whole import closure of `CriticalCase` (2,667 modules with the root) was
  compiled from the exported files with the verifier's per-module command (`lean -j1 -M8192`, and `-M12288` alone for a
  module that stops at that limit), without lake. No errors, no `sorry`. No module stopped at `-M8192`, so none needed
  the retry at `-M12288`. The peak was 7.6 GB (`CriticalCase.CD.Main.RootedLocalBound`, 8 seconds); the slowest module
  took 42 seconds (`HigherDimLQGMetric.ConvField.RateIntegral`), the slowest new one 38 seconds
  (`CriticalCase.CD.Radial.ThinBand`). The 2,667 modules took 3.1 compiler-hours (25 minutes on eight cores), the 151
  new ones 20 compiler-minutes.
- **Focused certificate:** the separate critical-case certificate (replaced by the next section's merged ones),
  compiled at `-M12288` against that build, **passed**. Both axiom
  reports list only `propext`, `Classical.choice` and `Quot.sound`. The whole-declaration audit covered 50,410 project
  declarations (141,894 reachable), with the three standard axioms only. Peak memory was 7.9 GB (12 seconds).
- **Combined certificate:** `Certificate.lean` and every module of its import closure are byte-identical to the previous
  release, on whose staged tree it passed at `-M12288`; no `CriticalCase` module is in that closure. It was not compiled
  again here.
- **Public workflow:** it performs the fresh rebuild of all 25,725 modules, the twelve focused certificates and the
  combined certificate. The new library adds 151 modules, about 20 compiler-minutes (an estimated ten minutes on
  the two CI compilers), none of which needs the alone retry. The last complete record (the run for the release before
  the small-parameter one) compiled all its modules within the first four of the six build jobs, with the fourth at 137
  of its 270 minutes; the small-parameter release added about half an hour, so six build jobs remain enough.

To reproduce:

```sh
lake exe cache get
lake build CriticalCase ConformalDimension.AllTargets MinkowskiContent.AllTargets
lake env lean results/conformal-dimension-exponential-metrics/Check.lean
lake env lean results/minkowski-content/Check.lean
lake env leanchecker --fresh CriticalCase.Frozen.MK.Theorem11Crit
lake env leanchecker --fresh CriticalCase.Frozen.CD.Theorem12Crit
```

## One guide per paper: the critical case merged into the conformal-dimension and Minkowski-content guides (2026-12-13)

**What changed.** No Lean library file changed. The critical-case guide (`results/critical-case/`) was merged into the
guides of its two papers, at their existing paths:
[conformal dimension](results/conformal-dimension-exponential-metrics/) (Theorem 1.2 at γ = √(2d),
`CriticalCase.CD.theorem12_crit`) and [Minkowski content](results/minkowski-content/) (Theorem 1.1 at γ = √(2d),
`CriticalCase.MK.theorem11_crit`). Each guide now covers the subcritical case and the critical case, carries the
non-vacuity disclosure (the critical theorems are conditional on the existence of a continuous critical metric, which is
not constructed in Lean), and has its paper's list of gaps and imprecisions at criticality (`PAPER-FLAWS.md`, the
corresponding part of the former joint list). The repository index has one row per paper. `results/critical-case/` was
removed.

**Certificates.** Each paper's focused certificate (`Check.lean` in its guide) now also imports its critical frozen
module, runs `assert_no_sorry` and `#print axioms` on the critical theorem and `assert_no_sorry` on its provider, and
includes `CriticalCase` in its whole-declaration audit. The separate critical-case certificate is gone, so
`scripts/verify.py` has one entry fewer in `RELEASE_AUDITS` (eleven focused certificates in all). The workflow is
unchanged. The comment in the library root `CriticalCase.lean` that points to the former guide is part of the
source-hashed release and was kept byte-identical.

**Checks on the staged tree.**
- **Source scan:** VERIF_SCAN
- **Compile:** VERIF_COMPILE
- **Focused certificates:** VERIF_CHECKS

## Nonexistence of local Q-covariant measures in every dimension d ≥ 2 (2026-12-13)

**What was added.** `LocalMeasureNonexistence`: Theorem 1.2 and its corollary of *A higher-dimensional nonexistence
theorem for local Q-covariant measures*, **in full**, for every d ≥ 2 and 0 < Q < √(2d), with no assumptions, together
with the independence of the note's reference field from the representative of the log-correlated field
([guide](results/local-measure-nonexistence/), with the note's gaps and imprecisions).

The new root is `LocalMeasureNonexistence`, a library root written for this release that imports the two frozen theorem
modules (which import the three frozen definitions and the two providers). Its import closure has 1,742 local modules.
Of these, 1,697 were already released (336 `HigherDimLQGMetric`, 271 `LQGMetric`, 263 `ParameterizedWalk`, 243
`LBMHigherDim`, 181 `GMCTilings`, 144 `BouRabeeGwynne`, 107 `QuantumZipper`, 71 `HigherDimLFPP`, 31 `ReflectedWalk`,
21 `LQGDimension`, 18 `ConformalDimension`, 8 `GaussianLQG`, 3 `MinkowskiContent`) and are unchanged, so the export
adds 45 files without changing any previously released file. The 44 library files are copied byte-for-byte from source
commit `a48114539fbdf08e025107a5e937f16155557dd9` (the commit of the `theorem12` seal and kernel replay); the 5 of them
in the closure of `repIndep` are also byte-identical at commit `fb6f03b8d`, where `repIndep` was kernel-replayed. The
development's smoke-test module and root, which no frozen module imports, are not included.

Against the development build, all 1,697 released dependencies are byte-identical. No vendored `BrownianMotion` module
and no `PositiveQMetric` module is in the closure. Lean `v4.34.0-rc2` and Mathlib `a4c8ef0a` match the existing
release. The lakefile gains `lean_lib LocalMeasureNonexistence`, the manifest one root. `scripts/verify.py` compiles
the focused certificate `results/local-measure-nonexistence/Check.lean` after the existing ones (`RELEASE_AUDITS`).
As in the previous releases, the theorems are not imported by `Certificate.lean`, which is unchanged, and the workflow
is not changed (45 small modules).

**Checks before export (development records).**
- **Frozen statements.** Four statement audits (the first failed the first draft on two points, which the revision
  fixed); the author approved the exact Lean code of the five frozen declarations on 12 December 2026, before any
  proof work. A guard checked at every later step that no frozen statement and none of the 27 pinned inputs changed.
- **Seals.** Both theorems are sealed with two keys: only the body changed (`by exact` the provider), the statement
  hash is unchanged, `propext`, `Classical.choice`, `Quot.sound` only; independent refute-first second-key audits.
- **Kernel replay from an empty environment:** `lake env leanchecker --fresh LocalMeasureNonexistence.Frozen.RepIndep`
  (exit 0, 19 min) and `lake env leanchecker --fresh LocalMeasureNonexistence.Frozen.Theorem12` (exit 0, 20 min), both
  on 13 December 2026.

**Checks on the staged tree.**
- **Source scan:** passed for all 25,770 files (`scripts/verify.py --scan-only`).
- **Library scan:** no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` or heartbeat option in the
  45 files; no private paths, machine names or e-mail addresses.
- **Focused certificate:** `results/local-measure-nonexistence/Check.lean`, compiled against the development build
  (whose files are byte-identical to the export), **passed**. Both axiom reports list only `propext`,
  `Classical.choice` and `Quot.sound`. The whole-declaration audit covered 29,359 project declarations (118,889
  reachable), with the three standard axioms only.
- **Fresh compile:** not repeated on the staged tree; the public workflow compiles the 45 new modules from the exported
  files.

To reproduce:

```sh
lake exe cache get
lake build LocalMeasureNonexistence
lake env lean results/local-measure-nonexistence/Check.lean
lake env leanchecker --fresh LocalMeasureNonexistence.Frozen.RepIndep
lake env leanchecker --fresh LocalMeasureNonexistence.Frozen.Theorem12
```

## The small-disorder constant of whole-space LFPP in every dimension d ≥ 2 (2026-12-13)

**What was added.** `LFPPSmallDisorder`: Theorem 1.1 of *The small-disorder constant for exponential metrics of the whole-space
log-correlated field*, **in full**, for every d ≥ 2, with no assumptions ([guide](results/lfpp-small-disorder/), with the
[list of the paper's gaps and imprecisions](results/lfpp-small-disorder/PAPER-FLAWS.md)).

The new root is `LFPPSmallDisorder`, a library root written for this release that imports the frozen theorem module (which
imports its provider). Its import closure has 511 local modules. Of these, 435 were already released (152 `HigherDimLFPP`, 110
`HigherDimLQGMetric`, 65 `LQGMetric`, 59 `QuantumZipper`, 47 `LQGDimension`, 2 `GaussianLQG`) and are unchanged, so the export
adds 77 files without changing any previously released file. The 76 library files are copied byte-for-byte from source commit
`ead9e4b7999773cb3cc3e387bcc7dfad1cc8f51a` (the commit of the seal and of the kernel replay). The development's superseded and
unused modules, which the frozen module does not import, are not included.

Against the development build, all 435 released dependencies are byte-identical. No vendored `BrownianMotion` module is in the
closure. Lean `v4.34.0-rc2` and Mathlib `a4c8ef0a` match the existing release. The lakefile gains `lean_lib LFPPSmallDisorder`,
the manifest one root. `scripts/verify.py` compiles the focused certificate `results/lfpp-small-disorder/Check.lean` after the
existing ones (`RELEASE_AUDITS`). As in the previous releases, the theorem is not imported by `Certificate.lean`, which is
unchanged, and the workflow is not changed (77 modules; two numerical certificates evaluated by `decide +kernel` take a few
seconds each).

**Checks before export (development records).**
- **Frozen statement.** Two statement audits; the author approved the exact Lean code on 12 December 2026, before any proof work.
  A guard checked at every later step that the frozen statement and none of the 25 pinned inputs changed.
- **Seal.** Two keys: only the body changed (`by exact` the provider), the statement hash is unchanged, `propext`,
  `Classical.choice`, `Quot.sound` only; an independent refute-first second-key audit (closure of 77,991 constants).
- **Kernel replay from an empty environment:** `lake env leanchecker --fresh LFPPSmallDisorder.Frozen.Theorem11` (exit 0,
  13 December 2026).

**Checks on the staged tree.**
- **Source scan:** passed for all 25,847 files (`scripts/verify.py --scan-only`).
- **Library scan:** no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` or heartbeat option in the 77 files
  (two finite `maxRecDepth` options in the certificate files); no private paths, machine names or e-mail addresses.
- **Focused certificate:** `results/lfpp-small-disorder/Check.lean`, compiled against the development build (whose files are
  byte-identical to the export), **passed**. All axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The
  whole-declaration audit covered 15,688 project declarations (92,208 reachable), with the three standard axioms only.
- **Fresh compile:** not repeated on the staged tree; the public workflow compiles the 77 new modules from the exported files.

To reproduce:

```sh
lake exe cache get
lake build LFPPSmallDisorder
lake env lean results/lfpp-small-disorder/Check.lean
lake env leanchecker --fresh LFPPSmallDisorder.Frozen.Theorem11
```

## Existence and uniqueness of LQG metrics at nonpositive charge, in dimension d ≥ 3 (2026-12-23)

**What was added.** `NonposCharge`: Theorems A and B of *Existence and uniqueness of LQG metrics at nonpositive charge*, **in
full**, for every d ≥ 3, every ξ > 0, every white-noise kernel, and every pinning by a smooth compactly supported probability
density or by the unit sphere, with no other assumptions ([guide](results/nonpositive-charge-metric/), with a
[table of 165 numbered results](results/nonpositive-charge-metric/RESULTS.md)).

The new root is `NonposCharge`, a library root written for this release that imports the module of the final theorems. Its import
closure has 4,860 local modules. Of these, 4,325 were already released (938 `HigherDimLQGMetric`, 841 `LQGMetric`, 743
`QuantumZipper`, 634 `PositiveQMetric`, 262 `ParameterizedWalk`, 250 `LBMHigherDim`, 148 `GMCTilings`, 144 `BouRabeeGwynne`, 124
`HigherDimLFPP`, 98 `SupercriticalLQGUniqueness` with 6 `SLU*`/`BR1Bridges`/`NV1Evidence` modules, 38 `LQGDimension`, 31
`ReflectedWalk`, 25 `ConformalDimension`, 21 `GaussianLQG`, 9 `MinkowskiContent`, 9 `HigherDimLQGContinuity`, 2
`SupercriticalConformalCovariance`, 1 `InteractingSLE`, 1 `SmallGammaGeodesics`) and are unchanged. The export adds 535 files: the
533 files of `NonposCharge` and two modules of the positive-Q development which the earlier release did not need,
`PositiveQMetric.S03.ClusterTail` and `PositiveQMetric.Prelim.E21StationaryCouplingReal` (copied byte-for-byte from its source
commit `cef45748405ac530e2c387acd5ec669c95224b2c`). No previously released file changes.

**How the library files differ from the development files** (source commit `a80d431099278dd7d44536e62a5561959a767766`). 485 are
byte-identical. 39 differ in comments only. Seven differ in imports and in a few declarations, one is new, and one is the library
root. The reason is that four development files with the statements of intermediate results before they were proved, whose
proofs are all in other files, were still imported by a few modules. They are not released. The one proved lemma of
these files that is used is now in `Proofs/S02CM.lean`. Four hypotheses and one conclusion of
`Proofs/S11BindMain.lean` (`exists_binding_profile_of_inputs`), which were named there by reference to such statements, are written out in
`Proofs/S11BindDefs.lean`. Three lemmas of `Checks/S11.lean` which used such statements are left out; they are proved in
`Proofs/S11CntAE.lean`. The manifest records these transformations file by file (`release_transform`). Theorems A and B and all
definitions below them are unchanged.

Against the development build, the 4,325 released dependencies and the two added modules have the same code as the files that the proofs were compiled with; 57 of them
differ in comments. Lean `v4.34.0-rc2` and Mathlib `a4c8ef0a` match the existing release. The lakefile gains `lean_lib
NonposCharge`, the manifest one root. `scripts/verify.py` compiles the focused certificate
`results/nonpositive-charge-metric/Check.lean` after the existing ones (`RELEASE_AUDITS`). As in the previous releases, the
theorems are not imported by `Certificate.lean`, which is unchanged. The workflow is not changed: in the last public run, its fifth and
sixth build jobs had nothing left to compile.

**Checks before export (development records).**
- **Statements.** Two independent audits by AI reviewers of the Lean statements of Theorems A and B and of all definitions below them, one for the
  wording and one for the truth and for degenerate cases, before the proof work. The statement files were fixed by checksum, and
  the types of the proved theorems were compared with them.
- **Clean rebuild** of all modules of the library on 23 December 2026, without errors.
- **Kernel:** `leanchecker` replayed all 535 modules of the development library without an error (each module against its
  compiled imports; Mathlib and the previously released libraries were not replayed again).

**Checks on the staged tree.**
- **Source scan:** passed for all 26,382 files (`scripts/verify.py --scan-only`).
- **Library scan:** no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` in the new files; no private paths,
  machine names or e-mail addresses.
- **Compile:** all 533 files of `NonposCharge` were compiled from the exported text with the verifier's per-module command
  (`lean -j1 -M8192`), against compiled dependencies with the same code. No errors.
- **Kernel, exported text:** `leanchecker` replayed the 532 modules with declarations of this build without an error. The remaining file, the library
  root `NonposCharge.lean`, contains only imports and was not replayed.
- **Focused certificate:** `results/nonpositive-charge-metric/Check.lean`, compiled against that build, **passed**. All axiom
  reports list only `propext`, `Classical.choice` and `Quot.sound`. The whole-declaration audit covered 76,753 project
  declarations (177,472 reachable), with the three standard axioms only.
- **Fresh compile of the dependencies:** not repeated on the staged tree; the public workflow compiles every module from the
  exported files.

To reproduce:

```sh
lake exe cache get
lake build NonposCharge
lake env lean results/nonpositive-charge-metric/Check.lean
```

## Conformal covariance of exponential metrics at every set-to-set charge, in every dimension d ≥ 2 (2026-12-24)

**What was added.** `AllChargeCovariance`: Theorem 1.1 of *Conformal covariance of exponential metrics at every set-to-set charge*,
**in full**, for every d ≥ 2, every ψ > 0, every sign of the charge, every conformal diffeomorphism between open subsets of ℝ^d and
every locally admissible field, with no other assumptions ([guide](results/all-charge-conformal-covariance/), with a
[comparison with the numbered results of the paper](results/all-charge-conformal-covariance/RESULTS.md)).

The new root is `AllChargeCovariance`, a library root written for this release. It imports the module of the final theorems and one
file with checks of the definitions. Its import closure has 8,821 local modules. Of these, 8,702 were already released (2,095
`PositiveQMetric`, 1,502 `SupercriticalLQGUniqueness` with 6 `SLU*`/`BR1Bridges`/`NV1Evidence` modules, 1,405 `LQGMetric`, 981
`HigherDimLQGMetric`, 769 `QuantumZipper`, 509 `NonposCharge`, 262 `ParameterizedWalk`, 250 `LBMHigherDim`, 250
`SupercriticalConformalCovariance`, 148 `GMCTilings`, 144 `BouRabeeGwynne`, 130 `HigherDimLFPP`, 107 `LQGDimension`, 41
`GaussianLQG`, 31 `ReflectedWalk`, 29 `ConformalDimension`, 19 `SmallGammaGeodesics`, 14 `HigherDimLQGContinuity`, 9
`MinkowskiContent`, 1 `InteractingSLE`) and are unchanged. The export adds 119 files: the 118 files of `AllChargeCovariance` and one
module of the positive-Q development which the earlier releases did not need, `PositiveQMetric.Metric.PlanarBridge` (copied
byte-for-byte from its source commit `cef45748405ac530e2c387acd5ec669c95224b2c`). No previously released Lean file changes.

**How the library files differ from the development files** (source commit `69d97e3a50438122dddbd609e3ec3c9aa5c41855`). 13 are
byte-identical. 103 differ in comments only. In `CerStruct.lean` one line differs as well: `open NonposCharge hiding noise_scaling`
is now `open NonposCharge`, because the hidden name belongs to a development file which is not released. One file is the library root. The
development file with the statements of the two theorems before they were proved is not released; `ProofFinal.lean` has the same
statements, with proofs. The manifest records these transformations file by file (`release_transform`).

Of the 8,702 released dependencies, 8,681 have the same code as the files that the proofs were compiled with, up to comments. The other
21 are files whose code was changed in an earlier release: 8 of `NonposCharge` (see the previous section; one of them was written for
that release) and 13 planar files in which names of internal lemmas were changed. These 21 were compiled again for the checks below.

Lean `v4.34.0-rc2` and Mathlib `a4c8ef0a` match the existing release. The lakefile gains `lean_lib AllChargeCovariance`, the manifest one
root. `scripts/verify.py` compiles the focused certificate `results/all-charge-conformal-covariance/Check.lean` after the existing ones
(`RELEASE_AUDITS`). As in the previous releases, the theorems are not imported by `Certificate.lean`, which is unchanged. The workflow is
not changed. The import closures are large: 68 of the new modules exceed the limit of 8,192 MB, so the verifier compiles each of them a second time,
alone, with 12,288 MB, as it does for every such module.

**Checks before export (development records).**
- **Statements.** Two independent audits by AI reviewers of the Lean statements and of all definitions below them, one for the
  wording and one for the truth and for degenerate cases. The statement files were fixed by checksum before the proofs of the theorem,
  and the types of the proved theorems were compared with them.
- **Clean rebuild** of the 116 modules of the library below the two theorems, in a separate copy of the source commit, on 23 December
  2026, without errors.
- **Kernel:** `leanchecker` replayed these 116 modules without an error (each module against its compiled imports; Mathlib and the previously
  released libraries were not replayed again).

**Checks on the staged tree.**
- **Source scan:** passed for all 26,501 files (`scripts/verify.py --scan-only`).
- **Library scan:** no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` in the new files; no private paths,
  machine names or e-mail addresses.
- **Compile:** the 119 new files and the 21 files named above were compiled from the exported text with the verifier's per-module command
  (`lean -j1 -M8192`, and `-M12288` for the 68 modules which stop at the first limit), against compiled dependencies with the same code. No errors.
- **Kernel, exported text:** `leanchecker` replayed the 139 of these 140 modules which have declarations (117 of `AllChargeCovariance`, and the 22 other ones)
  without an error, each against its compiled imports. The remaining file, the library root `AllChargeCovariance.lean`, contains only
  imports and was not replayed.
- **Focused certificate:** `results/all-charge-conformal-covariance/Check.lean`, compiled against that build, **passed**. All axiom
  reports list only `propext`, `Classical.choice` and `Quot.sound`. The whole-declaration audit covered 138,981 project
  declarations (241,923 reachable), with the three standard axioms only.
- **Fresh compile of the dependencies:** not repeated on the staged tree; the public workflow compiles every module from the
  exported files.

To reproduce:

```sh
lake exe cache get
lake build AllChargeCovariance
lake env lean results/all-charge-conformal-covariance/Check.lean
```

## Additional library files (24 December 2026)

This change adds 17 files to the shared libraries and changes no released Lean file: 16 modules of `InteractingSLE` and the module
`MathFin.Probability.Brownian.Ito.ItoFormulaRemainder` of the vendored `MathFin` (4,484 lines). They are supporting lemmas (Brownian
motion in the half plane, extremal length, harmonic measure and boundary continuity, a time change for martingales) which no released
theorem uses. A formalization in preparation builds on them, and this makes every module it imports from these libraries public.

The files are byte-identical to the files of the development library at commit `0ffd58f86b0b856a455afb227d0d551721456bed`; the manifest
records this file by file. The 12 modules which no other released module imports are listed as `roots` in `source-manifest.json`, so the
workflow compiles all 17. No theorem of `Certificate.lean` or of `results/` depends on them; those files are unchanged, and so are the lakefile and the workflow.

**Checks on the staged tree.**
- **Source scan:** passed for all 26,518 files (`scripts/verify.py --scan-only`), with exact import closure.
- **Library scan:** no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` in the new files; no private paths, machine
  names or e-mail addresses.
- **Compile:** all 17 files were compiled from the exported text with the verifier's per-module command (`lean -j1 -M8192`), against
  compiled dependencies with the same code. No errors.
- **Axioms:** everything the declarations of the 17 modules depend on (91,760 declarations, Mathlib included) uses only the axioms
  `propext`, `Classical.choice` and `Quot.sound`.
- **Kernel:** `leanchecker` replayed each of the 17 modules against its compiled imports without an error.
- **Not repeated:** the fresh compile of the dependencies; the public workflow compiles every module from the exported files.

## Continuity in the Weyl parameter in every dimension d ≥ 2, and the critical metric with its subcritical limit in d ≥ 3 (2026-12-24)

**What was added.** Two libraries, for two papers.

- `ChargeContinuity`: the Main theorem, Corollary 8.3 (on the whole axis ψ > 0) and Corollary 9.2 of *Almost sure continuity of
  log-correlated metrics in the Weyl parameter*, **in full**, for every d ≥ 2. The Main theorem has the hypotheses of the paper; for the
  canonical metrics of Corollary 9.2 nothing is assumed ([guide](results/charge-parameter-continuity/), with a
  [comparison with the numbered results of the paper](results/charge-parameter-continuity/RESULTS.md)).
- `SubcriticalLimit`: Theorems A and B of *Critical exponential metrics in higher dimensions: Euclidean topology and the subcritical
  limit*, **in full**, for every d ≥ 3, with no other assumptions ([guide](results/critical-metric-subcritical-limit/), with a
  [comparison with the numbered results](results/critical-metric-subcritical-limit/RESULTS.md)). Theorem B uses the continuity theorem of
  `ChargeContinuity`.

The new roots are `ChargeContinuity` and `SubcriticalLimit`, library roots written for this release. Together they import 11,442 local
modules. Of these, 10,774 were already released (2,716 `SupercriticalLQGUniqueness` with 7 `SLU*`/`BR1Bridges`/`NV1Evidence` modules, 2,096
`PositiveQMetric`, 1,413 `LQGMetric`, 1,303 `HigherDimLQGMetric`, 769 `QuantumZipper`, 510 `NonposCharge`, 446 `HigherDimLQGContinuity`,
262 `ParameterizedWalk`, 250 `LBMHigherDim`, 250 `SupercriticalConformalCovariance`, 148 `GMCTilings`, 144 `BouRabeeGwynne`, 131
`HigherDimLFPP`, 108 `LQGDimension`, 69 `AllChargeCovariance`, 64 `GaussianLQG`, 31 `ReflectedWalk`, 29 `ConformalDimension`, 19
`SmallGammaGeodesics`, 9 `MinkowskiContent`, 1 `InteractingSLE`) and are unchanged. The export adds 668 files:

- 447 files of `ChargeContinuity` (source commit `cb00b2ebcad47f2ff90a4999893cac6d3b2f9455`);
- 81 files of `SubcriticalLimit` (source commit `0969d11779719c53dab0b085829b025b71d0aadf`);
- 133 files of `StrongConfluence` (source commit `43782ba481f2f59ff8e03123d3f4f94cbd0b3918`): supporting files on geodesics and
  exponential metrics at every charge, which both libraries use. They have no root of their own. Some of their definitions are not used
  by a theorem of this release; nothing is claimed about these definitions;
- 7 modules of the positive-Q development which the earlier releases did not need (source commit
  `cef45748405ac530e2c387acd5ec669c95224b2c`): `Lit.CMCompletedBound`, `Lit.CMCompletedCounting`, `Lit.CMCounting`, `Lit.CMDensity`,
  `Lit.CMEventBound`, `S03.FilledHoles` and `S03.ThinBoundary` in `PositiveQMetric`.

No previously released Lean file changes.

**How the library files differ from the development files.** 78 are byte-identical. 585 differ in comments only. Two are the library
roots. In the other three the code differs as well, because the development files with the statements of the theorems before they were
proved are not released:

- `ChargeContinuity/Proofs.lean`: the six main theorems have their statements written out. In the development file the type of each is
  given as the type of the earlier statement. That the types agree was checked by Lean (below).
- `ChargeContinuity/SkelSJoin7.lean`: the same for six auxiliary theorems.
- `StrongConfluence/NoiCanon.lean`: it imports the module `NonposCharge.Proofs.S02CM`, which an earlier release wrote for this purpose, in
  place of the development file.

The manifest records these transformations file by file (`release_transform`).

Of the 10,774 released dependencies, 10,753 have the same code as the files that the proofs were compiled with, up to comments. The other
21 are files whose code was changed in an earlier release: 6 of `NonposCharge`, `AllChargeCovariance/CerStruct.lean` and 14 planar files.
These 21 were compiled again for the checks below.

**Checks before export (development records).**
- **Statements.** For each paper, two independent audits by AI reviewers of the Lean statements and of all definitions below them, one for the
  wording and one for the truth and for degenerate cases. The statement files were fixed by checksum before the proofs of the main theorems.
- **Clean rebuild** of the modules of both libraries below their main theorems, in separate copies of the source commits, on 24 December 2026,
  without errors.
- **Kernel:** `leanchecker` replayed these modules without an error (each module against its compiled imports; Mathlib and the previously
  released libraries were not replayed again).

**Checks on the staged tree.**
- **Source scan:** passed for all 27,186 files (`scripts/verify.py --scan-only`), with exact import closure.
- **Library scan:** no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` in the new files; no private paths,
  machine names or e-mail addresses.
- **Compile:** the 668 new files and the 21 files named above were compiled from the exported text with the verifier's per-module command
  (`lean -j1 -M8192`, and `-M12288` for the 498 modules which stop at the first limit), against compiled dependencies with the same code. No errors.
- **Statements:** the types of the 8 main theorems (6 of `ChargeContinuity.Proofs`, 2 of `SubcriticalLimit.Proofs`) are the types fixed
  before the proofs, and each theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
- **Kernel, exported text:** not replayed separately; the replay above is that of the development files.
- **Focused certificates**, compiled against that build with the memory option of the verifier: `results/charge-parameter-continuity/Check.lean`
  **passed** (16 axiom reports; 154,563 project declarations, 257,815 reachable), and `results/critical-metric-subcritical-limit/Check.lean`
  **passed** (15 axiom reports; 163,664 project declarations, 267,136 reachable). All reports list only the three standard axioms.
- **Fresh compile of the dependencies:** not repeated on the staged tree; the public workflow compiles every module from the exported files.

Lean `v4.34.0-rc2` and Mathlib `a4c8ef0a` match the existing release. The lakefile gains three libraries, the manifest two roots.
`scripts/verify.py` compiles the two focused certificates after the existing ones (`RELEASE_AUDITS`). As in the previous releases, the
theorems are not imported by `Certificate.lean`, which is unchanged. The workflow is not changed.

To reproduce:

```sh
lake exe cache get
lake build ChargeContinuity SubcriticalLimit
lake env lean results/charge-parameter-continuity/Check.lean
lake env lean results/critical-metric-subcritical-limit/Check.lean
```

## Odd-dimensional fields and quantum cones, all main results (2026-12-24)

**What was added.** The library `OddDimQuantumCones`: Theorems A, B and C, the spectral formulas (2.4) and (2.5), Theorem 7.1,
Proposition 7.2, Theorem 7.3 and Corollary 7.4 of *Odd-Dimensional Fields and Quantum Cones*, **in full**, under the hypotheses of the paper
and with no other assumptions ([guide](results/odd-dimensional-fields-and-quantum-cones/), with a
[comparison with the numbered results of the paper](results/odd-dimensional-fields-and-quantum-cones/RESULTS.md)). The remark with (7.5) is not
formalized. The guide replaces the earlier coverage note, which recorded the moving-average identity and the cone limits only. The earlier
theorems are still used: Theorems A, B and C are derived from them.

The new root is `OddDimQuantumCones`, a library root written for this release. It imports 1,259 local modules including itself. Of these,
1,199 were already released (263 `ParameterizedWalk`, 203 `LBMHigherDim`, 184 `GMCTilings`, 151 `HigherDimLQGMetric`, 144 `BouRabeeGwynne`,
92 `QuantumZipper`, 79 `LQGMetric`, 32 `HigherDimLFPP`, 31 `ReflectedWalk`, 13 `LQGDimension`, 7 `GaussianLQG`) and are unchanged. The export
adds 60 files (source commit `8890107d2df1a82c91cbf47f39d107c67bbde447`). No previously released Lean file changes.

**How the library files differ from the development files.** 54 are byte-identical, two differ in comments only, and one is the library root.
In the other three the code differs as well, because the development files with the statements of the theorems before they were proved are
not released:

- `OddDimQuantumCones/Proofs.lean`: the nine main theorems have their statements written out. In the development file the type of each is
  given as the type of the earlier statement. That the types agree was checked by Lean (below).
- `OddDimQuantumCones/RsAssembly.lean` and `OddDimQuantumCones/RsMain.lean`: the same for the types of (2.5) and Proposition 7.2.

The manifest records these transformations file by file (`release_transform`). All 1,199 released dependencies have the same code as the files
that the proofs were compiled with, up to comments.

**Checks before export (development records).**
- **Statements.** Two independent audits by AI reviewers of the Lean statements and of all definitions below them. The statement files were
  fixed by checksum before the main theorems were proved.
- **Clean rebuild** of the 77 modules of the library below its main theorems (68 with declarations and nine empty ones, which are not
  released), in a separate copy of the source commit, on 24 December 2026, without errors.
- **Kernel:** `leanchecker` replayed the 68 modules with declarations without an error (each module against its compiled imports; Mathlib and the
  previously released libraries were not replayed again).

**Checks on the staged files.**
- **Source scan:** passed (`scripts/verify.py --scan-only`), with exact import closure.
- **Library scan:** no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` in the new files; no private paths,
  machine names or e-mail addresses.
- **Compile:** the 60 new files were compiled from the exported text with the verifier's per-module command (`lean -j1 -M8192`), against
  compiled dependencies with the same code. No errors.
- **Statements:** the types of the nine main theorems are literally the types fixed before the proofs, and each theorem depends only on
  `propext`, `Classical.choice` and `Quot.sound`.
- **Kernel, exported text:** `leanchecker` replayed 59 of the 60 modules without an error, each against its compiled imports. The other one, the
  library root, contains only imports.
- **Focused certificate**, compiled against that build: `results/odd-dimensional-fields-and-quantum-cones/Check.lean` **passed** (22 axiom
  reports, all with only the three standard axioms; 22,194 project declarations, 109,080 reachable).
- **Fresh compile of the dependencies:** not repeated on the staged files; the public workflow compiles every module from the exported files.

Lean `v4.34.0-rc2` and Mathlib `a4c8ef0a` match the existing release. The lakefile gains one library, the manifest one root. In
`scripts/verify.py` (`RELEASE_AUDITS`) the certificate takes the place of the one of the coverage note. As in the previous releases, the
theorems are not imported by `Certificate.lean`, which is unchanged. The workflow is not changed.

To reproduce:

```sh
lake exe cache get
lake build OddDimQuantumCones
lake env lean results/odd-dimensional-fields-and-quantum-cones/Check.lean
```

## Almost sure convergence of LFPP, all couplings, charges and dimensions (2026-12-24)

**What was added.** The library `AlmostSureLFPP`: the Theorem of page 1 and Corollary 1.1 of *Almost sure convergence of Liouville first passage
percolation: All positive couplings, all signs of the charge and all d ≥ 2*, **in full**, for every d ≥ 2, every ψ > 0 and every sign of the
charge, with no other assumptions ([guide](results/almost-sure-lfpp/), with a
[comparison with the numbered results of the paper](results/almost-sure-lfpp/RESULTS.md)). For the heat kernel and the sharp cutoff the fields
are taken in versions which are jointly continuous in the cutoff and the position; that such versions exist is proved. Sections 6 and 7 of the
paper are replaced by another argument.

The new root is `AlmostSureLFPP`, a library root written for this release. It imports 10,612 local modules including itself. Of these,
10,221 were already released (2,718 `SupercriticalLQGUniqueness`, 2,096 `PositiveQMetric`, 1,412 `LQGMetric`, 982 `HigherDimLQGMetric`,
769 `QuantumZipper`, 520 `NonposCharge`, 262 `ParameterizedWalk`, 250 `LBMHigherDim`, 250 `SupercriticalConformalCovariance`, 148
`GMCTilings`, 144 `BouRabeeGwynne`, 130 `HigherDimLFPP`, 119 `StrongConfluence`, 107 `LQGDimension`, 100 `SupercriticalLFPPAS`, 45
`AllChargeCovariance`, 41 `GaussianLQG`, 31 `ReflectedWalk`, 29 `ConformalDimension`, 19 `HigherDimLFPPAS`, 19 `SmallGammaGeodesics`, 14
`HigherDimLQGContinuity`, 9 `MinkowskiContent` and 7 single files of other libraries) and are unchanged. The export adds 391 files: 390 of the library (source commit
`560725fe1a58417f7b1b028aaa8384a69dd4eb06`) and `StrongConfluence/PlaneCoord.lean`, a supporting file on the coordinates between ℂ and ℝ² (source commit
`84b024c4f664ab9c7a9d11a6782735ae321ab1af`). No previously released Lean file changes.

**How the library files differ from the development files.** 380 are byte-identical, five differ in comments only, and one is the library root. In
the other five the code differs as well, because the development file with the statements of the theorems before they were proved is not
released:

- `AlmostSureLFPP/Proofs.lean`, `JoinRest.lean`, `SkelTopC.lean` and `SkelTopNow.lean`: the statements of the main theorems are written out. In the
  development files the type of each is given as the type of the earlier statement. That the types agree was checked by Lean (below).
- `AlmostSureLFPP/ChgMain.lean`: one import.

The manifest records these transformations file by file (`release_transform`). Twenty of the released dependencies have other code than the
files that the proofs were first compiled with (changes of earlier releases), and one is in the released libraries only; these 21 were compiled again for the checks below.

**Checks before export (development records).**
- **Statements.** Two independent audits by AI reviewers of the Lean statements and of all definitions below them. The statement files were
  fixed by checksum before the main theorems were proved.
- **Clean rebuild** of the 390 modules of the library below its main theorems (389 are released here, one has the statements before they were proved), in a separate copy
  of the source commit, on 24 December 2026, without errors.
- **Kernel:** `leanchecker` replayed these 390 modules without an error (each module against its compiled imports; Mathlib and the
  previously released libraries were not replayed again).

**Checks on the staged files.**
- **Source scan:** passed (`scripts/verify.py --scan-only`), with exact import closure.
- **Library scan:** no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` in the new files; no private paths,
  machine names or e-mail addresses.
- **Compile:** the 391 new files, and the 21 above, were compiled from the exported text (`lean -j1 -M12288`, the second limit of the verifier), against
  compiled dependencies with the same code. No errors.
- **Statements:** the types of the twelve main theorems are literally the types fixed before the proofs, and each theorem depends only on
  `propext`, `Classical.choice` and `Quot.sound`.
- **Kernel:** the five files whose code differs and `StrongConfluence/PlaneCoord.lean` were replayed by `leanchecker` in the exported form, without an error. The other
  files have the code which was replayed before export.
- **Focused certificate**, compiled against that build: `results/almost-sure-lfpp/Check.lean` **passed** (28 axiom
  reports, all with only the three standard axioms; 155,980 project declarations, 259,228 reachable).
- **Fresh compile of the dependencies:** not repeated on the staged files; the public workflow compiles every module from the exported files.

Lean `v4.34.0-rc2` and Mathlib `a4c8ef0a` match the existing release. The lakefile gains one library, the manifest one root, and
`scripts/verify.py` one certificate (`RELEASE_AUDITS`). As in the previous releases, the
theorems are not imported by `Certificate.lean`, which is unchanged. The workflow is not changed.

To reproduce:

```sh
lake exe cache get
lake build AlmostSureLFPP
lake env lean results/almost-sure-lfpp/Check.lean
```

## Critical percolation of thick points in every dimension d ≥ 3 (2026-12-24)

**What was added.** The library `ThickPoints`: Theorems 1.1, 1.2, 10.1, 11.1 and 12.1, Corollaries 9.1 and 9.2, display (1.2) and the two formulas for the
threshold α_c(d) of *Critical percolation of thick points in every dimension at least three*, **in full**, with no other assumptions
([guide](results/critical-thick-point-percolation/), with a [comparison with the numbered results of the paper](results/critical-thick-point-percolation/RESULTS.md)).
The paper gives no range of d for Theorem 10.1; it is proved for d ≥ 3. Propositions 7.3 and 9.3 and the error rates (6.1), (6.12), (6.13) are not
formalized. Sections 5 and 6 of the paper are replaced by another argument, and several other steps have another form.

The new root is `ThickPoints`, a library root written for this release. It imports 11,062 local modules including itself. Of these,
10,702 were already released (2,718 `SupercriticalLQGUniqueness`, 2,096 `PositiveQMetric`, 1,412 `LQGMetric`, 982 `HigherDimLQGMetric`,
769 `QuantumZipper`, 521 `NonposCharge`, 389 `AlmostSureLFPP`, 274 `LBMHigherDim`, 263 `ParameterizedWalk`, 250 `SupercriticalConformalCovariance`, 204
`GMCTilings`, 144 `BouRabeeGwynne`, 130 `HigherDimLFPP`, 120 `StrongConfluence`, 107 `LQGDimension`, 100 `SupercriticalLFPPAS`, 45
`AllChargeCovariance`, 41 `GaussianLQG`, 37 `ConformalDimension`, 31 `ReflectedWalk`, 19 `SmallGammaGeodesics`, 19 `HigherDimLFPPAS`, 14
`HigherDimLQGContinuity`, 9 `MinkowskiContent` and 8 files of other libraries) and are unchanged. The export adds 360 files: 359 of the library (source commit
`b647a77119e8c1fbb8f23e6a0875ea02adfc5177`) and `PositiveQMetric/S04/CompactSetsConv.lean`, a supporting file on distances between
compact sets for the smoothed field (source commit `cef45748405ac530e2c387acd5ec669c95224b2c`). No previously released Lean file changes.

**How the library files differ from the development files.** 332 are byte-identical, 25 differ in comments only (one of them is the supporting file), and one is the
library root. In two files the code differs, because the development files with the statements of the theorems before they were proved are not released:
`ThickPoints/StatementBKernels.lean` keeps only its two definitions, and in `ThickPoints/OhFinal.lean` the statements of five theorems are written out in place of
references to the earlier statements. The statements of all 35 theorems are written out in `ThickPoints/Proofs.lean`.
The manifest records these transformations file by file (`release_transform`). Twenty-five of the released dependencies have other code than the
files that the proofs were first compiled with (changes of earlier releases), and one is in the released libraries only; these 26 were compiled again for the checks below.

**Checks before export (development records).**
- **Statements.** Four audits by AI reviewers of the Lean statements and of all definitions below them, two for Theorem 1.1 with the first formula and two for the
  other theorems. The versions for every kernel were added after them. The statement files are fixed by checksum.
- **Clean rebuild** of the 358 modules of the library below its main theorems (357 are released here, one has the statements before they were proved), in a separate copy
  of the source commit, on 24 December 2026, without errors.
- **Kernel:** `leanchecker` replayed these 358 modules without an error (each module against its compiled imports; Mathlib and the
  previously released libraries were not replayed again).

**Checks on the staged files.**
- **Source scan:** passed (`scripts/verify.py --scan-only`), with exact import closure.
- **Library scan:** no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` in the new files; no private paths,
  machine names or e-mail addresses.
- **Compile:** the 360 new files, and the 26 above, were compiled from the exported text (`lean -j1`, with the memory limits of the verifier), against
  compiled dependencies with the same code. No errors.
- **Statements:** the types of the 35 main theorems are the types fixed before (literally), and each theorem depends only on
  `propext`, `Classical.choice` and `Quot.sound`.
- **Kernel:** `StatementBKernels`, `OhFinal`, `StatementBCheckChaos` and `PositiveQMetric/S04/CompactSetsConv.lean` were replayed by `leanchecker` in the exported form, without an error. The
  other files have the code which was replayed before export.
- **Focused certificate**, compiled against that build: `results/critical-thick-point-percolation/Check.lean` **passed** (57 axiom
  reports, all with only the three standard axioms; 163,987 project declarations, 267,765 reachable).
- **Fresh compile of the dependencies:** not repeated on the staged files; the public workflow compiles every module from the exported files.

Lean `v4.34.0-rc2` and Mathlib `a4c8ef0a` match the existing release. The lakefile gains one library, the manifest one root, and
`scripts/verify.py` one certificate (`RELEASE_AUDITS`). As in the previous releases, the
theorems are not imported by `Certificate.lean`, which is unchanged. The workflow is not changed.

To reproduce:

```sh
lake exe cache get
lake build ThickPoints
lake env lean results/critical-thick-point-percolation/Check.lean
```

## License line in the headers (24 December 2026)

The repository is released under the Apache License 2.0 ([`LICENSE`](LICENSE)). In 8,002 files, 7,990 of `InteractingSLE` and 12 of `QuantumZipper`, the header of
the project still had the words "All rights reserved."; it now has the line "Released under Apache 2.0 license as described in the file LICENSE."
Only these comments change: without comments every file is equal to the one before. The manifest has the new checksums, and names the change in
`release_transform`. Headers of code by others are not touched.
