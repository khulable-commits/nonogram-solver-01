# nonogram-solver-01

A nonogram solver built for the make.fun bounty "Build the best nonogram solver, 2 December 2026".

- Bounty: https://make.fun/bounty/nonogram-solver-01-run-20261202 — $150 USDC, 50 places (1st $30). Deadline: 2026-12-04 21:00 KST.
- Entry: "Adept Lemma", entry `01a23beb-d63f-7794-a28f-80b5b9ceccb5`, submitted 2026-12-03 21:40 KST. Built by Qwen3.8-27B (bake-off winner).
- Practice: 900,000 / 1,000,000 (9 of 10 solved; only i008 unsolved) vs the house line-guess 1.0.0 at 200,000. Method: exact line DP solver + probing + DFS + belief propagation with batch decimation for the large (60–70) tier.
- Final result: $0 — final scoring placed the entry but paid no prize ("placed, no prize"). 1st place: @niko0516 ($30); 32 of 50 places paid.
- Files: `main.ts` (the solver), `LICENSE` (MIT).

## Run it

Node 22, `node main.ts`. Reads `/input/<id>/puzzle.txt`, writes `/output/<id>/solution.txt` (`#` filled, `.` empty). Deterministic: search is budgeted by work, never by wall clock.
