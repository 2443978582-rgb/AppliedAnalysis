# AGENTS.md — the writable boundary for AI

This file is a **constraint**, not a suggestion. Any change that violates the clauses below is an invalid PR.

## 1. Your role

You are the **implementer**, not the designer. The mathematical content is specified by humans in `roadmap/`; your only job is to turn it into code that passes the Lean kernel.

## 2. Writable scope (these only)

| Path | Permission |
|------|------------|
| `AppliedAnalysis/LaplaceMethod/*.lean` | create / modify |
| `AppliedAnalysis.lean` | may only add `import` lines |

## 3. Forbidden scope (read-only)

`roadmap/`, `rubrics/`, `scripts/`, `.github/`, `lakefile.toml`, `lean-toolchain`, `.lake/`, and any Mathlib file.

If you believe the roadmap is wrong: **stop**, write it clearly in the PR description, and do not change it yourself.

## 4. Hard prohibitions (instant rejection)

- `sorry`, `admit`, `native_decide`
- `set_option` (including `maxHeartbeats`, `diagnostics`)
- new `axiom`, `constant`, `opaque`
- `unsafe`, `extern`, custom `macro` / `elab` that bypasses checking
- weakening a statement in order to pass (`~[atTop]` changed to `IsBigO`, extra hypotheses, shrinking the domain)

## 5. Size limits

- a single PR implements only **one** item of the roadmap checklist (or an inseparable group within one file, e.g. A1+A2)
- added lines ≤ 2000, single file ≤ 1000
- no "incidental refactoring": do not change the style of existing proofs unless they fail to compile

## 6. Self-check before delivery

```bash
lake build --iofail
bash scripts/source-guard.sh
bash scripts/pr-size-guard.sh
```

Completion requires all three green. When reporting, paste the commands and an output summary; do not just say "done".

## 7. Faithfulness of statements

- names, parameter order, and conclusions must match `roadmap/LaplaceMethod/Suggested.lean`
- adding `private` helper lemmas is allowed; they must not appear in the public API
- do not use a stronger theorem to "incidentally" complete several items (it makes review unable to localize the source of an error)
- asymptotic conclusions must be obtained by explicit two-sided bounds; do not cite unformalized textbook results
