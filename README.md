# feasnum

Feasible numbers: Esenin-Volpin's ultra-intuitionism, with a proof checker that counts.

Alexander Esenin-Volpin proposed that the natural numbers are not one series. There are *feasible* numbers
(осуществимые, réalisables), closed under successor, which do not reach 10¹², and from 1959 to 1995 he claimed that
on this basis one can prove ZF consistent. Classically the theory "0 is feasible; if n is feasible so is n+1; θ is not
feasible" is inconsistent for every closed term θ. What the contradiction costs depends on what is counted, and the
whole subject is in that dependence. Making it precise needs a logic where the size of a proof is part of what a proof
is. A proof checker already counts.

The programme was never completed and never refuted. The reviewers of 1962–1975 say they could not reconstruct the
argument; none exhibits an error; Kreisel argues that as described it cannot work; the author says where the holes are.

## What the reading changed

The first version of this README said the contradiction needs "a derivation with more than 2^1000 steps". That is true
of one kind of derivation.

- **Normal derivations, or F never under a quantifier.** The successor axiom must be used val(θ) times. Parikh's bound
  is exact here (`artifact/`: 13·2^n + 7 lines for θ = 2^n, with exactly 2^n uses).
- **With cut on formulas that quantify over F.** ¬F(2^1024) is refuted in **124 lines**, largest formula 66 symbols,
  with F closed under successor only (`artifact/feas.py`, machine-checked). A tower of height h costs 57h − 26 lines.
- **Parikh 1971** does not bound steps. Theorem 2.2a bounds n·e*(r, ½k(k+1)) below by val(θ): n uses of the successor
  axiom in a tree-form proof, k quantifier axioms on F-formulas, r their quantifier count, e* an iterated exponential
  of height r. His non-feasible number has to be a tower. (`sources/10-parikh-1971.md`)
- **Sazonov 1995** does not bound steps either. His metatheorem: every *normal* proof of ⊥ in FEAS contains a *term*
  of at least 2^1024 symbols; the length of the proof is unrestricted, and modus ponens is not a rule.
  (`sources/11-sazonov-1995.md`)
- **Esenin-Volpin's own measure** is the number of formula occurrences, and his cut rule has a third premise: the two
  occurrences of the cut formula must be *identified*, and identification is a process that can fail to finish.
  (`sources/03-esenine-volpine-1961.md`, `sources/08-reviews-1962-1975.md`)

## What is here

| | |
|---|---|
| `sources/` | One note per primary source: exact citation, where the text is, what it says with definitions and theorems quoted by page (Russian and French in the original with a gloss), what is unclear, what a counting kernel should take from it. `00-the-find.md` is the note that started this. |
| `QUESTIONS.md` | The open questions, each stated so that a machine could settle or bound it. |
| `DESIGNS.md` | Five designs for a kernel that counts, with judgement, data structure, measure, cost, reach, and what would make each wrong. No winner. |
| `MAP.md` | Who has worked on this since and what each left open; the threads where it was argued, with the best objection from each. |
| `artifact/` | A small checker that computes every size measure in the literature for a derivation, the theories as axioms, and the classical contradiction in three forms with its counts as functions of the bound. `python3 artifact/feas.py`. |

Sources by number: 01–09 Esenin-Volpin (1959, 1960, 1961, 1964, 1970, 1981, 1995), the reviews, Neretin. 10–11 Parikh,
Sazonov. 20–25 Gandy, Isles, Geiser, Dragalin, Orevkov 1990. 30–36 Nelson, Buss, Pudlák, Orevkov 1982, Carbone.
40–48 Dummett, Wright, Magidor, Gaifman, Dean, Kornai, Van Bendegem, Mannucci–Cherubin, Zeilberger.

The papers themselves are not in the repository. Most of the Esenin-Volpin texts are scans collected by Yu. Neretin at
http://www.mat.univie.ac.at/~neretin/esenin/volpin1.html.

## Starting points, as they stand

1. **Read the originals.** Done for the five versions of the main work, the 1964 congress report and the 1995 talk.
   The ZF argument is in `QUESTIONS.md` Q6 as ten steps with the unstated ones marked.
2. **The parts made exact.** Parikh and Sazonov are read and restated; neither is mechanised (Q3b, Q4b).
3. **Relatives.** Notes exist for those listed above. Not read: Vopěnka, Mycielski, Lavine, Troelstra–van Dalen §1.5.
4. **A kernel that counts.** Five designs; none built beyond the Python checker in `artifact/`.
5. **Sazonov's theory, entered.** Not done: FEAS₀ is not a fixed list in the paper (Q4a).
6. **The search from the other side.** Upper bounds collected (Q2); no minimality result; no search run (Q2a).
7. **The ZF sketch, entered.** Not done. The conditions C that Lemma 1 needs were never published (Q6a).
8. **Where this touches the rest.** Not started.
