# Zeilberger 2001, "'Real' Analysis is a Degenerate Case of Discrete Analysis"

**Citation.** Doron Zeilberger, "'Real' Analysis is a Degenerate Case of Discrete Analysis". Transcript of a plenary talk at the International Conference on Difference Equations and Applications (ICDEA 2001), Augsburg, Aug. 1, 2001; the copy read is the author's file dated Nov. 27, 2001. The publication in the conference proceedings was not looked up.
**Text.** `/Users/ember/paperbin/zeilberger2001-real-analysis-is-a-degenerate-case-of-discrete-analysis.pdf` (+ `.txt`), from `https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/real.pdf`. Born-digital; displayed formulas are broken across lines in the `.txt` but legible. Page numbers below are those of this 8-page file.
**Read.** Full text. None of his "Opinions" were read.

## What it says

It is a talk with a proposal stated in two sentences and no development. It cites no one on foundations; Esenin-Volpin, Parikh and Sazonov are not mentioned. The word "ultrafinitism" is used with the qualification "I think that the philosophy that I am advocating here is called ultrafinitism" (p. 8).

**The proposal (p. 2), under the heading "Towards a FINITE (and hence RIGOROUS) Foundation of Mathematics":**

> "(i) The mathematical (and physical) universe is a huge (but FINITE) DIGITAL computer.
> (ii) the traditional real line is a meaningless concept. Instead the real REAL 'line', is neither real, nor a line. It is a discrete necklace! In other words R = hZ_p, where p is a huge and unknowable (but fixed!) prime number, and h is a tiny, but not infinitesimal, 'mesh size'.
> Hence even the potential infinity is a meaningless concept."

"Since h is so tiny, and p is so large, and both are unknowable, they should be denoted by symbols, like h and c in physics, and π and e in math" (pp. 2–3). And: "It is probably possible to deconstruct the whole of traditional mathematics along finitism, but I doubt whether it is worth the effort" (p. 3).

**Definitions given (pp. 3–5).** Derivative: "Df(x) := (f(x + h) − f(x))/h, where h is the Fundamental mesh size". Product rule "D(fg) = f(Dg) + (Df)g + h(Df)(Dg)". Integral: "∫_a^b f(x)dx := h · Σ_{i=0}^{(b−a)/h} f(a + ih)". The classical derivative is then the symbolic specialisation "f′(x) := (f(x + h) − f(x))/h |_{h=0}, which in Maple would read: subs(h=0, simplify((f(x+h)-f(x))/h))" (pp. 4–5). The stated thesis: "continuous analysis is just the degenerate case h = 0 of the full h-theory" (p. 4).

**Irrationals and reals (p. 5).** "√2 ... What does exist is the symbol, which is just shorthand for an ideal object x that satisfies x² = 2." Reals are replaced by rational intervals: "π ∈ [31415/10000, 31416/10000] is correct and meaningful."

**Integers (p. 8).**

> "So I deny even the existence of the Peano axiom that every integer has a successor. Eventually we would get an overflow error in the big computer in the sky, and the sum and product of any two integers is well-defined only if the result is less than p, or if one wishes, one can compute them modulo p."

> "The phrase 'for all positive integers' is meaningless. One should replace it by: 'for finite or symbolic integers'. For example, the statement: '(n + 1)² = n² + 2n + 1 holds for all integers' should be replaced by: '(n + 1)² = n² + 2n + 1 holds for finite or symbolic integers n'. Similarly, Euclid's statement: 'There are infinitely many primes' is meaningless. What is true is: if p1 < p2 < ... < pr < p are the first r finite primes, and if p1 p2 ... pr + 1 < p, then there exists a prime number q such that pr + 1 ≤ q ≤ p1 p2 ... pr + 1. Also true is: if pr is the 'symbolic r-th prime', then there is a symbolic prime q in the discrete symbolic interval [pr + 1, p1 p2 ... pr + 1]."

On how he differs from the feasibility tradition (p. 8): "the ultrafinitists deny the existence of any infinite, not even the potential infinity, but their motivation is 'naturalistic', i.e. they believe in a 'fade-out' phenomenon when you keep counting. Myself, I don't care so much about the natural world. I am a platonist, and I believe that finite integers, finite sets of finite integers, and all finite combinatorial structures have an existence of their own".

On undecidability (p. 8): "The tiny fraction of first-order statements that are decidable are exactly those for which either the statement itself, or its negation, happen to be true for symbolic integers."

### (i) Formal system or model

A model, named but not specified: the numbers are hZ_p for one fixed unknown prime p, with either partial arithmetic (defined when the result is less than p) or arithmetic mod p. No language, axioms or rules. "Symbolic integer" is not defined.

### (ii) Objection to strict finitism or feasibility

None argued. The one distinction drawn is against the "fade-out" picture: his largest number is sharp and fixed, though unknown.

### (iii) Reply

Not applicable.

## What is unclear or disputed

- "Z_p" with p prime suggests the field; "well-defined only if the result is less than p" is the initial segment with partial operations. These are different structures and give different theorems (in the field every nonzero element has an inverse and p·1 = 0; in the segment neither holds). The text offers both "if one wishes".
- "Symbolic integer" carries the whole weight of the replacement for universal quantification. If a statement holds "for symbolic n" when it is a polynomial identity in n, then the symbolic statements are identities in a free structure, not statements about hZ_p; in Z_p as a field there are identities (n^p = n) that fail symbolically.
- The description of ultrafinitists as believing in a "fade-out" matches Van Bendegem's grey zone and Esenin-Volpin's feasible numbers; his own position, a sharp largest number p, is Van Bendegem's (s3) or Kornai's bound with the value left as a constant symbol.
- The claim about decidable first-order statements (p. 8) is not a theorem and is false under any reading I can give it.

## What a kernel that counts should take from it

- A largest number as an uninterpreted constant p with the only axioms being that arithmetic results are defined when they are below p. Euclid's theorem then has the guarded form quoted above: a hypothesis "p1···pr + 1 < p" in the statement. This is Van Bendegem's "margin text" written into the theorem, and a kernel can carry such guards as side conditions on terms.
- The contrast case for the feasibility predicate: here ∃x ∀y (y ≤ x) is true and successor is partial; in the Parikh and Sazonov theories F is closed under successor and no largest feasible number exists. A kernel should be able to state both and show which derivations survive in each.
- Nothing on proof length.
