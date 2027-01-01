<!-- See CONTRIBUTING.md. Keep a pull request to one subject. -->

## What changed

<!-- One or two sentences. Link the issue if there is one. -->

## For a statement

- [ ] New, ported (from: repository, commit, license) or a reformulation (of: theorem name)
- Depends on: <!-- theorems, definitions, vendored code, outside results -->
- Step of docs/RESEARCH_MAP.md it addresses: <!-- or "an adoption" / "a correction" -->

## Checks that passed

- [ ] `python3 scripts/check_ladder.py` and `python3 scripts/check_ladder.py --self-test`
- [ ] `lake build --wfail`
- [ ] `python3 scripts/check_traps.py` (with `--heavy` if list 3 is touched)
- [ ] `lake comparator --paranoid` with the comparator file of every list that changed
- [ ] `lake check`

## Review and tools

- [ ] Someone other than the author has read the mathematics (who, or "not yet")
- [ ] AI tools were used (which, and for what):
