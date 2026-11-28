# Start

Read `README.md`, `QUESTIONS.md`, `DESIGNS.md`, `MAP.md` and `artifact/` first, then the notes under `sources/`.

## Loose ends from the seeding pass

- `sources/20` to `25` (Gandy, Isles, Geiser, Dragalin, Orevkov 1990) are not yet folded into `QUESTIONS.md`: Q1's
  table lacks rows for the Dragalin and Orevkov 1990 measures, and Q5 still describes Orevkov's theorem as known
  only through a review. Theorem 1 was read from the paper (p. 243).
- The three "short proof" theorems (Parikh, Dragalin, Orevkov) use three incompatible size measures, none
  subsuming another; for a bound of 2^1000, Dragalin's and Orevkov's say nothing.
- Dragalin 1985 was read only at pp. 58-59. Not obtained: Geiser's full paper with proofs; Isles, "A finite analog
  to the Löwenheim-Skolem theorem".

## The first hard problems

- Q1: decide what a step is. The sources count nine or more different things and the theorems are not about the
  same quantity. A kernel has to pick, or carry several measures at once as `artifact/feas.py` does.
- Build one of the designs in `DESIGNS.md` far enough to check Parikh's theory and its contradiction with exact
  counts, then search for the shortest contradiction in each measure.
- The ZF consistency argument: Gandy calls his own account of it "something of a travesty", and Geiser's 1974
  paper does not formalise it. Reconstruct it from Esenin-Volpin's own texts (`sources/03`, `05`, `06`).
