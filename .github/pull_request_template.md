## What this PR does

<!-- Which roadmap item does it correspond to (F1 / F2 ...) -->

## Self-check list

- [ ] implements only one item of the roadmap checklist (or an inseparable group within one file)
- [ ] `lake build --iofail` passes
- [ ] `bash scripts/source-guard.sh` passes
- [ ] no `sorry` / `admit` / `native_decide` / `set_option`
- [ ] `#print axioms` contains only `propext` / `Classical.choice` / `Quot.sound`
- [ ] declaration names match `roadmap/LaplaceMethod/Suggested.lean` exactly
- [ ] `roadmap/`, `rubrics/`, `scripts/`, `.github/`, `lakefile.toml`, `lean-toolchain` are unmodified
- [ ] statements are not weakened (conclusions, hypotheses, and domains match the specification)
- [ ] added ≤ 2000 lines, single file ≤ 1000 lines
