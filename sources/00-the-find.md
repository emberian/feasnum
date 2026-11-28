# The find that started this

From `nextember/crawl/41-claude-soviet.md`, find 40, 2026-11-27. Unchecked beyond its quoted source.

### 40. Esenin-Volpin's feasible numbers
**What.** Alexander Esenin-Volpin (poet, dissident, logician) proposed an ultra-intuitionist foundation in which the natural numbers are not one series: there are *feasible* numbers, closed under successor but not containing 10^12, and he claimed a consistency proof for ZF on that basis. The programme was never completed and never refuted.
**Source.** Yuri Neretin's notes on 1968 (mat.univie.ac.at/~neretin/misc/1968plus.html): «"Осуществимые числа" - это те, которые не бесконечности. Есенин-Вольпин утверждал, что в рамках своей логики он может доказать…» ["Feasible numbers" are those which are not infinities. Esenin-Volpin asserted that within his logic he could prove…].
**Why not then.** It needs a logic in which the *length of a proof* is part of the semantics: a theory with "0 is feasible, feasible numbers are closed under successor, 2^1000 is not feasible" is inconsistent classically, but only by a proof of more than 2^1000 steps. Parikh (1971) and Sazonov (1995) made fragments exact.
**What changed.** A proof checker counts steps. One can build a kernel in which derivations are resource-bounded objects and "consistent for all proofs shorter than N" is a checkable statement.
**A crack.** A feasibility-aware proof kernel: Sazonov's theory of feasible numbers implemented with proof length as a first-class bound, then Esenin-Volpin's own sketch of the ZF consistency argument entered into it to see how far it goes before something specific fails. The object is the first mechanised ultrafinitist system.
**Opens.** A foundation matching what computers can actually do; a formal setting for "this number is too big to be meaningful", which cryptography assumes daily.

