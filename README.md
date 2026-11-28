# feasnum

Feasible numbers: Esenin-Volpin's ultra-intuitionism, with a proof checker that counts.

Alexander Esenin-Volpin proposed that the natural numbers are not one series. There are *feasible* numbers,
closed under successor, which do not reach something like 10^12, and he claimed that on this basis one can
prove ZF consistent. Classically the theory "0 is feasible; if n is feasible so is n+1; 2^1000 is not
feasible" is inconsistent, but only by a derivation with more than 2^1000 steps. So the theory is consistent
for every proof anyone can write down. Making that precise needs a logic where the length of a proof is part
of what a proof is. A proof checker already counts steps.

The programme was never completed and never refuted.

## What is here

`sources/00-the-find.md` is the note that started this. Everything else is a starting point, and every
external fact below is unchecked until `sources/` says otherwise.

## Starting points

1. **Read the originals.** Esenin-Volpin, "The ultra-intuitionistic criticism and the antitraditional program
   for foundations of mathematics" (1970, in *Intuitionism and Proof Theory*); his earlier «Анализ
   потенциальной осуществимости» (1959); «Le programme ultra-intuitionniste des fondements des
   mathématiques» (1961). Find what the ZF consistency argument actually is.
2. **The parts made exact.** Parikh, "Existence and feasibility in arithmetic" (1971): the feasibility
   predicate, and the theorem that short proofs cannot reach the contradiction. Sazonov, "On feasible numbers"
   (1995): a theory with a bound near 2^1000 and an explicit count of how long a contradiction must be.
3. **Relatives.** Nelson's *Predicative Arithmetic*; Buss's bounded arithmetic; Gandy and Dragalin on
   feasibility; Yessenin-Volpin's "collation" and "Zenon" series; Isles; Magidor; Bendegem's strict finitism;
   Kornai's explicit finitism; Zeilberger's opinions; Gaifman on vagueness and feasibility.
4. **A kernel that counts.** A small proof checker in which a derivation is an object with a size, cut is not
   free, and the judgement is "derivable in at most k steps". Decide what a step is: Parikh and Sazonov count
   differently, and the choice changes the theorems.
5. **Sazonov's theory, entered.** His axioms and his lower bound on the contradiction, checked.
6. **The search from the other side.** Look for the shortest actual derivation of the contradiction in each
   formulation. Cut and abbreviation make proofs shorter; how short can it get?
7. **The ZF sketch, entered.** As far as it goes, with the exact step where it needs something unstated.
8. **Where this touches the rest.** Cryptographic hardness as feasibility; proof-carrying code with a budget;
   the Kourovka and Novikov–Adian proofs, whose lengths are themselves near the edge of what is checkable.
