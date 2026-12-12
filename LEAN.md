# Building and inspecting the Lean proofs

Use [the theorem map](THEOREM-TO-LEAN.md) to find statements before starting a large build. The [recorded checks](VERIFICATION.md) were incremental. The commands below are a reconstruction procedure, not a report that this checkout has been cold-built.

## Inputs

Work in a fresh writable checkout at a fixed revision. Verify file hashes before building. Use Git, elan, and access to the locked packages or equivalent local mirrors. From [lean/](lean/) use [lean-toolchain](lean/lean-toolchain) (Lean 4.24.0), [lakefile.toml](lean/lakefile.toml) and [lake-manifest.json](lean/lake-manifest.json) together. The manifest fixes nine package revisions, including mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Do not run `lake update`. Stop if the lock changes. A source build of ProofWidgets may also require Node.js and npm.

Remove custom Lean search paths and package overrides. Keep all 9,833 Lean sources under `lean/` in place, including generated data and certificates. Of these, 144 modules belong to the Rank78 proof tree. The standalone audit under `evidence/` is separate. The proof starts from these sources, not from a generator, an audit transcript or an installed collection of project objects. Large certificates can take substantial time, memory and disk. Start with one root, limit concurrency to available resources and save the full output and exit status of each command.

## Explicit targets

Run from `lean/`. A bare `lake build` targets `BFEnv`, an environment probe. To inspect just the model, build `lake build +BFShared:olean`. For the three audited roots, build each module before running its audit:

```text
lake build +BFAbsolute.Rank78:olean
lake env lean ../evidence/Deterministic.lean
lake build +BFAbsolute:olean
lake env lean BFAbsolute/Cert/TailIntervals/PublicAudit.lean
lake build +BFAsymptotic:olean
lake env lean BFAsymptotic/AuditUpper.lean
```

Each audit imports just its own root. Running an audit file directly does not build missing imports. Check the type and the axiom list, not just the exit code. Compare against the [selected output](evidence/entry-checks.txt):

- [BFAbsolute.Rank78](lean/BFAbsolute/Rank78.lean) → [standalone audit](evidence/Deterministic.lean): Theorem 8.1. This file sits outside the project and explicitly imports only `BFAbsolute.Rank78`. Check that `BFAbsolute.Rank78.up_from_78` takes just k and the proof that k ≥ 78. The two table sums and both integer comparisons are discharged in [Final.lean](lean/BFAbsolute/Rank78/FixedBatchCertificate/Final.lean).
- [BFAbsolute](lean/BFAbsolute.lean) → [public audit](lean/BFAbsolute/Cert/TailIntervals/PublicAudit.lean): absolute bound and the earlier 149-bin theorem, including the certificate discharge `bands149`.
- [BFAsymptotic](lean/BFAsymptotic.lean) → [public audit](lean/BFAsymptotic/AuditUpper.lean): the uniform estimate and both limsup inequalities. For the fixed family and convergence inspect the separate declarations in the map.

A missing declaration, additional hypothesis, altered inequality, unexpected axiom, unresolved import, timeout or incomplete log is not a successful verification. Investigate any discrepancy before reporting a result.

## What counts as a rebuild?

Rechecking the roots against existing project objects is incremental. For an independent project rebuild use a new directory with no local build tree, project objects or private overlays. Disclose any external dependency caches. For a from-source rebuild including the locked packages, also exclude precompiled dependency caches and replace `lake build` with `lake --no-cache build` for each explicit target above. Prevent external cache injection, check what was actually loaded and run the same audits. The compiler remains a specified toolchain input. A flag alone does not establish a clean environment.

Record the commit, source and lock digests, package revisions, OS, compiler and Lake versions, resource limits, cache policy, commands, logs and exit statuses. Distinguish reuse within a single fresh build from reuse of objects supplied by another build. Report only the roots that finished.
