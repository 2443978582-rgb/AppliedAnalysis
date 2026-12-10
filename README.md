# AppliedAnalysis

A formalized mathematics library for applied analysis — **a minimal closed loop of the Tau Ceti-style AI collaboration workflow**.

Humans write only specifications (roadmap) and review rules (rubrics); AI implements within clearly defined boundaries; the Lean kernel is the final arbiter of correctness.

## Current status

| Item | Status |
|------|--------|
| Repository skeleton | ✅ Buildable (dependencies resolved, Mathlib v4.33.1) |
| Roadmap | 1 entry: `LaplaceMethod` (v1, not implemented) |
| Code | 0 lines implemented |
| Review rules | `rubrics/correctness.md` (v1) |

## Structure and boundaries

```
AppliedAnalysis/
├── AppliedAnalysis.lean        # Library root (imports only)
├── AppliedAnalysis/            # ← the only area AI may write
│   └── LaplaceMethod/          #   implemented per roadmap (currently absent)
├── roadmap/                    # ← human-only: specifications, AI read-only
│   └── LaplaceMethod/
│       ├── README.md           #   definitions, A1–A10 checklist, acceptance criteria
│       └── Suggested.lean      #   target signatures (authoritative)
├── rubrics/                    # ← human-only: review criteria
│   ├── _common.md
│   └── correctness.md
├── scripts/                    # ← human-only: mechanical guards
│   ├── source-guard.sh
│   └── pr-size-guard.sh
├── AGENTS.md                   # AI behaviour contract
└── .github/                    # CI and PR template
```

## Quick start

```bash
# 1. Lean toolchain (lean-toolchain: v4.33.1; Mathlib pinned to v4.33.1)
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y

# 2. Dependencies and cache (several GB on first run, mandatory)
lake exe cache get

# 3. Build
lake build --iofail

# 4. Mechanical guards
bash scripts/source-guard.sh
```

> `lake exe cache get` is the one step that "cannot be skipped, or nothing runs at all".
>
> If the build reports `failed to read file '.../*.olean'`: this is insufficient available memory on the local machine (importing Mathlib needs several GB resident). Close other programs and retry; it is unrelated to the repository configuration.

## Workflow

1. **Human**: add or remove deliverables in `roadmap/LaplaceMethod/README.md` and pin the signatures in `Suggested.lean`.
2. **AI**: implement per `AGENTS.md` in `AppliedAnalysis/LaplaceMethod/`, one item at a time, and self-check with the three commands.
3. **Review**: use `rubrics/correctness.md` for adversarial review (BLOCK by default, until a problem is found).

## Roadmap index

| Area | Status | Deliverables |
|------|--------|--------------|
| [Laplace method and asymptotic expansions](roadmap/LaplaceMethod/README.md) | Not implemented | 10 (A1–A10) |
