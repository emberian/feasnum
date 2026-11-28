# Finite ranges for positive set-theoretic deductions

A list of four arbitrary arrived numbers, repetitions allowed, has a set-coded enumeration. Split it into two lists, form their kernel union, and reindex their graphs. The resulting proof takes seven singleton and union occurrences. An explicit specialization and universal closures bring the tree to fifteen formula occurrences. Its two substitution arrows generate a third. One successor stroke suffices throughout. The pair codes and the graph itself live in a normalized set algebra of degree two.

The same calculus proves cancellation of singletons and both projections of a Kuratowski pair, constructs the nonempty subsets of a two-element set, collects the values of a declared function term, and proves shifted successor and coverage on the numeral sort. Each conclusion comes with the interpretation of **all** formula occurrences in its own finite cut. The proof trees are in the source and the binary prints their formulas and premise numbers. [Checker and proof constructors](kernel/src/zf_checks.rs) · [Command-line entry point](kernel/src/bin/zf_check.rs)

## The objects and the historical claim

In the Warsaw paper, $\mathrm{ZF}^-$ retains Power Set and omits Extensionality, Foundation and Choice. Equality remains available. The uniqueness proviso of Replacement compares both outgoing and incoming membership. Thus $u\equiv_* v$ requires the same members and also $u\in z\leftrightarrow v\in z$ for every $z$. The intuitionistic variant stabilizes atomic equality and membership and uses negative existence and disjunction in the axioms. The actual 1961 target $S$ adds a set of reals equinumerous with neither a numeral nor a proper part of itself. This last condition makes the distinction between list-finiteness and Dedekind finiteness essential. [1961, pp. 201–206](https://www.mat.univie.ac.at/~neretin/esenin/varshava-ev.pdf) · [French text and page notes](sources/03-esenine-volpine-1961.md)

Given a putative contradiction of $l_0$ formula occurrences, Esenin-Volpin assumes $l_0$ belongs to a series $N$ supporting iterated exponentiation (Trad). He sets $l=2^{l_0+k}$ with $k\le50$. Counting each event of a shorter series $K$ successively $l$ times gives $K_l$. The assertion that $l$ can be added at *each* event of this short series does substantive work. An ordinary finite segment has a last event. The branching process $D_l$ begins with $a_0,\ldots,a_{10^{12}l}$ and its threads are postulated isomorphic to $N$. It has no last bracket degree. The number $\alpha_1$ is zero. A seed $a_i$ contains $\alpha_i$ precisely when that numeral has arrived, $[d]$ contains $d$, and membership distributes over kernel union. Numerals have no members. On p. 209 he orders and deduplicates the kernels of a word. The sum $I$ of all seeds therefore contains the arrived **numbers**. A sum of brackets of seeds contains **sets**. [1961, pp. 206–210](sources/03-esenine-volpine-1961.md)

Here is the finite construction used below. Fix an available seed alphabet $A=\{a_0,\ldots,a_m\}$ and a finite arrival ceiling. Given the proof, compute its numeric horizon $j$ and degree horizon $\rho$. Set
$$
 K_j=\{\alpha_1,\ldots,\alpha_j\},\quad D_{-1}=\varnothing,\qquad
 D_r=\mathcal P^+\big(A\sqcup\{[d]:d\in D_{r-1}\}\big),\quad U=K_j\sqcup D_\rho.
$$
Here $\mathcal P^+$ means nonempty subsets. Equality of sets is equality of words. An unarrived seed and $a_0$ can be distinct empty objects. A singleton of a number is the seed $a_i$, of degree zero. A singleton of a set adds a bracket level. Binary $+$ is idempotent union of **tags**, so its degree is the maximum of the input degrees. To name a specified extension, take a seed for each number and a bracket for each set. Use $a_0$ if the extension is empty. This convention selects one representative without identifying coextensive objects.

## From the body of a proof to its range assignment

In 1961 a body uses true closed atomic axioms, intuitionistic predicate logic, MP, quantification and the Carnap rule. The latter asks for every admissible term instance. A body with a soul must meet three requirements. I concerns the denotation of its original termoids. II concerns denotation after multiplying accompanying arrows. III requires that the identifications, including those needed to explain products, can be enacted in genetic order. Its two local boundedness clauses concern identifiable seed termoids on arrow threads and exposed seeds on formula threads, after forgetting specified absent constant arrows. Finite parts have a common genesis in each process. The original Carnap task is larger than any such finite part. On p. 218 the author describes a gap in III. The later realizability sketch also requires assumptions about the correctness and completeness of the analysis. [1961, pp. 207–215, 217–221, including the transcription of III](reviews/astra-zf-1961-1981.md)

For the supplementary axiom p. 209 uses the certainly empty tail of seeds with $\tfrac12 10^{12}l<i\le10^{12}l$, a small set $W$ of the first $40+l$ numerals, its traditional powerset $R$, and a subfamily $U\subseteq R$ equinumerous with the tail of seeds. There are $2^{40+l}$ choices in $R$. The proposed exclusion of a short finiteness proof depends on controlling identifications involving the tail throughout the deduction. The parameter $U$ here denotes the paper's special set. In the finite-model formulas $U$ denotes the entire cut. [1961, pp. 209, 214–216](sources/03-esenine-volpine-1961.md)

The following table reads the lettered restrictions on $F(D_l,K_l)$ separately from soul conditions I–III. $R$ here denotes the proof with the premise proofs of inductive axioms pruned. The class called $L$ on p. 216 excludes certain numeric-singleton arrows in premise proofs. The final lettered clause L concerns a different object. [1961, pp. 215–217, 221–223, French transcription](reviews/astra-zf-1961-1981.md)

| Clause | Requirement and finite interpretation |
|---|---|
| A | Logic, equality, definitions, stable atoms, successor and numeric singleton existence, and induction over seeds, bracket and kernel sum. The checker has typed defining laws, finite Carnap presentations and a structural rule with one base per seed, a bracket step and a join step. Checking the join step for every word of the auxiliary slot covers all required kernel summands. |
| B | In proofs of structural-induction premises allow the induction slot's identity, constant-to-induction-slot arrows excluding numeric singletons, or induction-slot copies whose target has the required global left-side freshness. The fourth shape has a variable-containing source and a set destination. It must return a middle seed only by passing through that input, and its variable-containing superpositions must differ as functions from projections. The code checks the premise ancestry and certifies this last universal proviso. A permanent bracket tag both excludes a middle seed and distinguishes the diagonal from the bare seed. A second certificate checks seed reflection on valuations and closes diagonal function tables on a finite subalgebra. Failure to obtain a certificate bounds the admitted b4 language. |
| C | An explicit seed of an inductive axiom must have $i\le40+l$ or $i>\tfrac12 10^{12}l$. Both endpoints matter. With $l_0=2,k=1,l=8$, the finite Carnap conclusion can mention $a_{48}$ and fails at $a_{49}$. Its numeric induction variable can even be fictitious. |
| D | A definition in $R$ or in a proof for the class $L$ must be good (all explicit seeds pass C) or kept out of proofs of inductive axioms outside $L$. The finite term language has fixed constructors and gives the finite stock sum a distinguished name. |
| E | Every numeric instantiating termoid contains at most $l_0$ written successor signs. The checker also tests numeric subterms in the product family. Named numerals and the spelling $p(t)$ are distinguished. |
| F | A numeric-target arrow in $R$ is the designated $p(\alpha)\to\beta$, a variable copy, or a closed term to the target. The designated slots are part of the certificate. Basic arrows carried into $R$ count. |
| G, H | At most $l_0+k-1$ formula occurrences in $R$, and at most $l_0$ distinct variable slots in the full presentation. Removing the Carnap premises for G leaves their variables and term obligations in the other checks. |
| I | Outside the specified $L$ proofs the exceptional bad definition is the full seed sum $I$, limited to the proofs of the two indicated membership axioms. The finite coverage theorem below constructs and uses the whole finite sum. |
| J | On the specified nonforgotten threads there is at most one seed-to-variable arrow, each indicated binary function/seed pattern occurs at most once, and a seed-arrow destination cannot reappear as the source of a b3 copy. |
| K | The number of constant-free inductive axioms in the body is bounded by an event of $K_l$. |
| L | Added in proof for the supplementary axiom. Components of the $R$ of p. 209 (the set of traditional subsets of $W$) must enter symmetrically. The text leaves “symmetrically” informal. |

The implemented lettered gates are B, C, E, F, G and H for the displayed finite rules. D and I–L describe additional historical obligations. A certificate here does not decide the author's sense of relevance, forgotten arrows on an unending thread, or the symmetry of his supplementary axiom.

In 1970 the basic arrow is written in the reverse direction, $x\to t$. A comparison of the occurrences of $y$ permits composition of $x\to t(y)$ and $y\to s$. A finite presentation specifies subordinate Carnap tasks. The *envelope* includes the term interpretations, collations and exhaustions required by the whole deduction. Its new requirements are termhood, termoidal completeness, and strangeness to the task of unbounded metafunctions into a finished object's genetic predecessors. The proposed map from $K$ into a finite stock deliberately creates a Zenonian situation. The claim on p. 43 is that the symmetry of the axiom deductions survives their substitution throughout the putative contradiction. The paper refers the technical presentations elsewhere. [1970, §§11–14, pp. 29–43](https://doi.org/10.1016/S0049-237X%2808%2970738-9) · [Reading notes](sources/05-yessenin-volpin-1970.md)

In 1981 the unit of interpretation is a *regular system of texts*. Its main deduction has subordinate presentations of Carnap premises. Arrows can be covered, swallowed or absorbed under specified conditions. MP preserves them until final discharge. The author distinguishes fragments bounded by an available length, sense (a), and fragments restricting variable use at logical postulates, sense (b). His layers for the case $k=0$ have a numeral sort and a set sort, with per-variable ranges $f(x)\le m_j+w_x$. The weak and strict arrow inequalities give **wdc**. In the narrower **ed** proposal the depth of a quantified subformula is its number of free variables. The two sides restriction on quantified distribution requires the same free variables, and the treatment of Bernays and equality has further provisos. Subordination can add to the weight. [1981, pp. 274–282, 286–298](https://doi.org/10.1007/BFb0090740) · [Formula and page notes](sources/06-yessenin-volpin-1981.md)

## Positive finite-range theorem (Q6a)

Fix a finite annotated tree, its written length ceiling $L$, its seed alphabet and arrival ceiling. Each variable occurrence points to a declared numeric or set slot. The following conditions specify the fragment recognized here.

1. Terms are names, numeric successor, singletons, tag unions, $I$, the layer overset $\mathrm{hf}(x)$, sorted Separation on a given set and a typed image with a displayed single-valued term. Matrix formulas may contain arbitrary finite-slot quantifiers. A filter on a sort selects members of that sort. Each such input must fit its binder. An image must accept every member of its source and put every output in its declared output slot. A set-output collector uses a level above that slot. Two sorted filters and a union express a mixed Separation.
2. The leaves and rules have checked shapes. They include computed closed literals, defining laws, intuitionistic single-succedent propositional inferences, equality substitution, Pair membership and case analysis, the two listing lemmas below, generalization, Bernays instances, direct universal instantiation, MP and finite (Ca). Free parameters on a proof line are universally interpreted. Generalization from such a theorem has no open hypotheses. Conditional reasoning takes place inside implications. Substitution respects all quantifier and comprehension binders. For a seed synonym, the named instantiation rule checks the equality and records both arrows.
3. At MP the checker traverses the two premise occurrences part by part. Each child and slot label must agree before the parent identification succeeds. A different variable occurrence may share a slot only by the declared annotation. A change to another slot in a universal requires a checked instantiation and generalization. All ranges are solved **after joining** the proof. Structural identity, the proof order, and the arithmetic bounds B, C, E–H are separately checked.
4. Form the inequalities $h_y\ge h_x+d$ from each constructor input to its destination, with the declared floors and closed-term lower bounds. Copies and Separation cost zero, successor and set brackets cost one, union takes the maximum. A numeral singleton uses its arrived seed. A Power overset above candidate degree $r$ costs $r+1$. Tarjan's algorithm contracts strongly connected components. Any positive edge internal to a component rules out an assignment. On the remaining DAG take longest weighted paths. In the examples $h$ is the absolute cap (numeric zero has degree zero). The declared floors can include an already supplied initial segment.
5. Require at most $L$ occurrences in the whole tree. Construct $j$ from the greatest required numeric degree plus one and $\rho$ from the set caps and term bounds. Check termhood on every admissible assignment, all Condition II products, and an actual premise of the right form for **each value** in each final Carnap range. Every displayed line is also evaluated. A resource limit on explicit enumeration gives a separate diagnostic.

**Theorem.** For this term and proof language the inequalities have a solution exactly when the joined graph has no positive-cost cycle. The longest-path solution is componentwise least subject to the declared floors. For every tree meeting the above syntactic, denotation and exhaustion conditions, every line is true in its assigned ranges in $K_j\sqcup D_\rho$. In particular the closed root is true. This gives a proof-by-proof result for the intersection of a length fragment and a variable-use fragment. The parameter $L$ alone cannot imply existence of the assignment.

**Proof.** Summing a strict cycle would give $h_x\ge h_x+1$. With no such cycle each component has a single feasible cap, and the maximum of its incoming path bounds is both necessary and sufficient. Induction on terms now gives the degree bound. A filter can reproduce only members of its source. A declared image collects its actual output tags. Substitution into a quantified matrix is legitimate precisely because the value lies in the binder's computed range. The ordered-pair and list lemmas have the membership proofs below. Propositional steps and equality substitution preserve truth for each valuation. At MP collation gives the same middle formula with the same valuation and binder ranges. At (Ca) every value has a checked instance. For structural induction decompose a normalized word into its kernel summands, recursively build each bracket argument, and join the summands. All intermediate words needed for this construction lie in the induction range. Induction on the finite proof tree yields the assertion before the independent line evaluations are run.

For wdc the paper charges a nonvoid function on a C-cycle as strict. In this reconstruction Separation has the covering arrow to its input, and union has a weak dependency on each operand. The positive-cycle test applies to those justified degree bounds. It need not give the same verdict as counting every written function symbol on an uncovered arrow as strict.

This is a maximality statement for the **inequalities**, and an explicit sufficient calculus for the set-theoretic transfer. A degree-preserving map might admit a tighter bound than its advertised constructor cost. Further sound rules or alternative annotations can validate other proofs. The printed sources supply no absolute largest fragment of ordinary $\mathrm{ZF}^-$ or translation of all proofs of a given length. The finite (Ca) presentation enumerates values with names, using substitutivity for alternative names. It makes no claim to enumerate the unending threads of 1961.

The executable's `--ed` check imposes an additional, sufficient depth test within this calculus. Active value slots in variable arrows need a unique pair of quantifier depth and subordinate height. Add these to the declared base of the sort and check the arrows and finite interpretation again. This tests actual depth assignments without claiming to reconstruct all the paper's BSR axiom reformulations. The elementary $\forall x\exists y(y=p(x))$ passes with depths $0,1$ and a nine-object model. The Power example passes with its computed caps. The pair and list presentations need a larger arrow increment than their depth assignment supplies. The combined Infinity presentation uses its $\beta$ at different depths. A range for a separately declared Replacement output also needs an appropriate quantifier presentation for this stricter test. [1981, pp. 293–299](sources/06-yessenin-volpin-1981.md)

## The entered derivations

All main trees use $L=l_0=48,k=1$. Small $m$ is a chosen finite subalphabet. The Warsaw scale $2^{l_0+k}$ is used in the literal index tests. The list length $n$, number of elementary arrows, and number of proof lines are independent quantities. $R$ is pruned length, $F$ counts basic occurrences and $|\widetilde F|$ counts distinct arrow **terms** after the occurrence recursion. The last numeric column counts the largest number of successor signs in one such term.

| Deduction | Lines | $R$ | $F$ | $\lvert\widetilde F\rvert$ | max $p$ | $(m,j,\rho)$ | Exact $\lvert U\rvert$ |
|---|---:|---:|---:|---:|---:|---|---:|
| Singleton and ordered-pair projections | 29 | 29 | 1 | 1 | 0 | (3,1,2) | $2^{524291}$ |
| Listed union, $n=2$ | 9 | 9 | 2 | 3 | 1 | (2,2,2) | $2^{1026}+1$ |
| Listed union, $n=3$ | 12 | 12 | 2 | 3 | 1 | (3,3,2) | $2^{524291}+2$ |
| Listed union, $n=4$ | 15 | 15 | 2 | 3 | 1 | (4,4,2) | $2^{68719476740}+3$ |
| Pure $\{\in,=,[{\cdot}],+\}$ union listing, $n=4$ | 438 | 160 | 9 | 9 | 0 | (4,4,2) | $2^{68719476740}+3$ |
| Bounded Power and Separation | 11 | 11 | 1 | 1 | 0 | (2,2,1) | 1,025 |
| Term-witnessed Replacement | 5 | 5 | 2 | 2 | 0 | (2,2,1) | 1,025 |
| Graded Infinity and set singletons | 29 | 26 | 3 | 3 | 1 | (3,3,1) | 524,290 |

The large cardinalities follow from $d_{-1}=0$, $d_r=2^{m+1+d_{r-1}}-1$, $|U|=j+d_\rho$. They are exact ambient sizes. The evaluator constructs individual words on demand and enumerates the layers actually queried. For $\exists y(y=t\land B)$ there is exactly one possible witness, so checking its cap and $B(t)$ decides the quantifier even in the largest cut. The numeric values below are caps in degree units, with $K$ cap $h$ giving $h+1$ values.

### 1. Reading the coordinates of a pair

From $a\in[a]$ and $[a]=[b]$, equality substitution gives $a\in[b]$. The singleton membership law then gives $a=b$. For $P(a,b)=\{\{a\},\{a,b\}\}$ assume the same members for $P(a,b)$ and $P(c,d)$. Each of the two displayed members on either side occurs on the other. The resulting alternatives match the two directly or crosswise. In the direct case the singleton comparison gives $a=c$. Membership in the two inner unordered pairs then gives $b=d$, including the diagonal case. In the crossed case $\{a\}=\{c,d\}$ and $\{a,b\}=\{c\}$ give $a=b=c=d$. The proof tree uses one outer pair comparison and the four possible inner comparisons. Its pair lemma follows by taking the membership of both entries on both sides and splitting the finite disjunctions. Propositional case analysis and equality transitivity finish the projection.

The parameters $a,b,c,d$ all have cap zero, with 15 possible words each. A final existential exhibits the constructed pair $q$ containing $[a]$. Its arrow requires $h_q=2$. The proof also evaluates $a_2\ne a_3$ and their coextensiveness. Their distinct tag identities survive inside both coordinates. Written in kernel notation, the ordered pair is $[[a]]+[[a]+[b]]$. The tempting $[a]+[a+b]$ loses the second coordinate whenever its tags are already in $a$. Taking $a=a_2+a_3$ and the second coordinate successively $a_2,a_3$ gives the same code. The binary checks this collision.

### 2. A finite union with an actual counting domain

A line $\operatorname{Listed}(X,G;t_1,\ldots,t_n)$ carries the explicit set term
$$G=\{P(\alpha_1,t_1),\ldots,P(\alpha_n,t_n)\}.$$
It asserts that the domain is precisely the arrived counting segment $\alpha_1,\ldots,\alpha_n$, entry $i$ is $t_i$, and the range is the full extension of $X$. The evaluator decodes each graph member, checks its canonical ordered-pair code, checks functionality and all index positions, and compares the decoded range with the members of $X$. Repeated entries give a surjection. Keeping the first index for each distinct entry and reindexing in order yields the usual bijective listing. No choice is required on a displayed segment.

The singleton proof uses the one-pair graph. At a join, keep the left positions, translate each right position by the displayed left length, and form the graph on the concatenated segment. The two index domains are disjoint after translation. Membership in the union means membership on one of the two sides, giving surjectivity. The conclusion actually contains all translated numeral names and pair terms. Each application of this proved listing lemma costs one formula occurrence in this presentation. It hides no assumption of total arithmetic on $K$. All the particular indices must have arrived.

For $n=2,3,4$ the two block lengths are respectively $(1,1),(1,2),(2,2)$. There are $2n-1=3,5,7$ lines in the constructor subproof for arbitrary, possibly coincident entries. The rest of the tree abstracts the last slot $s$, instantiates it at $q$, abstracts $q$, instantiates at $p(i)$ and universally closes the remaining parameters. This gives $3n+3=9,12,15$ lines. The arbitrary-entry proof occurs before specialization in each trace. Both the arbitrary tuple and the successor instances are evaluated. The first $n-1$ slots have supplied floor $n-1$, while $s,q$ start at zero and $i$ starts at $n-2$. The computed caps are

| $n$ | $h$ by slot, in proof order |
|---:|---|
| 2 | $a=1,b=1,q=1,i=0$ |
| 3 | $a=2,b=2,c=2,q=2,i=1$ |
| 4 | $a=3,b=3,c=3,d=3,q=3,i=2$ |

The two basic arrows are $q\to s$ and $p(i)\to q$ in the 1961 notation. Their order in the proof allows the reverse product in $H_p$, giving the third arrow $p(i)\to s$. None of the three exceeds one stroke. Without the bracket above the ordered pairs the set $G$ itself would be missing at the top of the cut. [1961, explicit-list target on pp. 201–202 and pairing on p. 209](sources/03-esenine-volpine-1961.md)

To measure the actual deductive cost without the built-in `Listed` predicate or `JoinLists` macro, `pure_union_listing()` proves the $n=4$ union enumeration directly in $\{\in,=,[{\cdot}],+\}$ for arbitrary arrived entries $a_1,a_2,b_1,b_2$ ($c_1=[a_1]+[a_2]$, $c_2=[b_1]+[b_2]$, $I_4=[\alpha_1]+[\alpha_2]+[\alpha_3]+[\alpha_4]$):
$$\exists g\,\Big(\big(\forall z\,(z\in c_1+c_2\leftrightarrow\exists i\,(i\in I_4\land P(i,z)\in g))\big)\land\big(\forall i\,(i\in I_4\to\exists v\,(P(i,v)\in g\land\forall w\,(P(i,w)\in g\to w=v)))\big)\Big).$$
Using only singleton and binary-union membership equivalences, Kuratowski pair projection, Peano numeral distinctness ($\alpha_r\ne\alpha_s$ unfolded step by step without ground disequality axioms), and a four-case Carnap rule on $I_4$, the tree takes **438** formula occurrences ($R=160$ outside Carnap premises, $9$ basic arrows, $|\widetilde F|=9$, **19,712** explicit collation ticks, and **114,111** free-parameter valuations in $K_4\sqcup D_2$, with slot caps $a_1=a_2=b_1=b_2=z=i=v=w=3$ and $g=2$). The `--teeth` suite also verifies closed-term `groundEscape`: specializing a one-case Carnap proof of $\forall\alpha\,(\alpha=\alpha_1)$ at the closed arrived numeral $\alpha_2$ raises $h_\alpha$ from $0$ to $1$ and rejects the incomplete Carnap cover.

### 3. Nonempty subsets, including coextensive copies

Take $x=a_1+a_2$ with members $\alpha_1,\alpha_2$. At rank zero the seven nonempty words over $a_0,a_1,a_2$ include six with nonempty extension. Each of the three nonempty subsets of the two numerals has two such representatives, according as the silent $a_0$ tag occurs. The overset $\mathrm{hf}(x)$ contains every seed contribution and a bracket for **every** degree-zero word. It has degree one. Separate the set-sort members $u$ satisfying $u\subseteq x\land\exists t\,(t\in u)$, testing membership across the two sorts. This produces a collector with six members.

The entered implications give $z\subseteq x\Rightarrow z\in\mathrm{hf}(x)$ and the Separation membership equivalence. In general a set object of positive degree $r$ has a member of degree $r-1$ of the set sort. Thus an object of degree above $f(x)$ cannot be a subset of $x$. This justifies the overset implication even when the inquiry slot is higher than the candidate cap. Here the filter binder has $h_u=0$, the inquiry has $h_z=1$, the existential collector has $h_y=1$ and the numeric inquiry has $h_n=1$. The resulting universal membership equivalence covers all 1,023 set objects. The other conjunct excludes both numerals, which have no members. Generalization, a named witness and MP give existence. [1981, pp. 286–289](sources/06-yessenin-volpin-1981.md)

The five-line Replacement tree uses $t(i)=\{i\}$ on the same two members. Its candidate slot $z$ has cap zero. The actual values are the distinct words $a_1,a_2$, so the collector has extension $\{a_1,a_2\}$ and degree one. The map-into rule checks the declared output sort and range. The collector arrow reserves one further degree. The caps are $h_i=1,h_y=1,h_z=0$. The general printed axiom has a twice-occurring comparison arrow and a collector arrow to $\mathrm{hf}(z)$. The functional term here supplies literal uniqueness for each input. This witnesses the overset implication by constructing the exact image. The earlier four-object candidate experiment represents all 16 subimages one layer higher. [Replacement on pp. 288–289](sources/06-yessenin-volpin-1981.md) · [Four-object computation](reviews/zf_finite_checks.py)

### 4. Graded Infinity on the seed sum

Here $I=a_0+a_1+a_2+a_3$. Three ground membership axioms and one (Ca) give $\forall\beta\,(\beta\in I)$. An existential step exhibits the set witness equal to $I$ at degree zero. From $p(\alpha)=p(\alpha)$ and $p(\alpha)\in I$, use the declared witness $p(\alpha)$, MP and generalization to obtain
$$\forall\alpha^1\exists\beta^2\;(\beta=p(\alpha)\land\beta\in I).$$
The proof includes $p(\alpha)\ne\alpha_1$ and $p(\alpha)=p(\delta)\Rightarrow\alpha=\delta$ over the indicated input ranges. There are two input numerals and three result numerals. The separate set-constructor conjunct proves $\forall a^0\exists b^1\,(b=[a]\land a\in b)$. It covers all 15 base words. In slot order the caps are $\alpha=1,\beta=2,a=0,b=1,\delta=1,I_{\rm witness}=0$.

The source's $I^0$ contains numbers, so the small Peano laws and coverage are the relevant Infinity postulates at $k=0$. Bracketing a set belongs to the set sort. Keeping these two operations typed gives the positive theorem without constructing an injection from all three members of a finite $I$ into a proper subset of themselves. [1981, pp. 284–285, 288–289, 292](sources/06-yessenin-volpin-1981.md)

## Arrow products, boundaries and ordinary axioms

**Q6d.** For $a=(t\to x)$ and $b=(s\to y)$, put $a\times b=(s[t/x]\to y)$. At an occurrence $p$ let $S=F_p^*$ be the union of families above it in the proof order. The two stages are
$$
G_p=\{f_p\}\cup\{a\times f_p:a\in S\},\quad
H_p=\{g\times b:g\in G_p,\ b\in S\},\quad F_p=S\cup G_p\cup H_p.
$$
Different occurrences of the same arrow remain different stages. Arrows on separate branches are incomparable until a lower occurrence uses the inherited family. Multiple elementary arrows introduced together in the finite calculus have the same predecessors. The root's family is $\widetilde F$. Computing the entire occurrence family suffices for the 1961 “every finite subfamily” test here. Induction on occurrences, using monotonicity of each set union and product image, embeds the result for every selected subfamily in the full result. The two choices from $S$ in the product of a product are independent. [1961, p. 211, French definition](reviews/astra-zf-1961-1981.md)

For $s$ unary occurrences of cost at most one, the three stages bound the maximum stroke count respectively by $M_{s-1}+1$, $2M_{s-1}+1$ and their maximum. Start with $p(v)\to u$ and then use $p(u)\to v$ at each remaining occurrence. The previous $p^M(v)\to u$ can serve twice to make $p^{2M+1}(v)\to u$. Thus the sharp maximum is $2^s-1$. The attainment calculation concerns Condition II syntax before enforcing wdc or the designated f0 restriction. The independently enumerated two-variable chains attain the same maxima. [1961, p. 211 and 1970, p. 36](reviews/astra-zf-1961-1981.md) · [Independent enumeration](reviews/zf_finite_checks.py)

| Occurrences $s$ | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Distinct arrows on the attaining chain | 1 | 5 | 13 | 29 | 61 |
| Maximal strokes | 1 | 3 | 7 | 15 | 31 |
| 1970 upper estimate $2^{2^s}$ | 4 | 16 | 256 | 65,536 | 4,294,967,296 |

For the entered list proof the number of occurrences is two and the measured maximum is one. Its arrows point along a single compatible dependency path. G bounds *formula* occurrences in the pruned body. Recovering the historical scale from the unary estimate would also require a bound on effective arrow stages per occurrence.

**The two obstructions at a splice.** The first deduction instantiates $\forall x\,P(x)$ at $p(y)$ and generalizes $y$. The second instantiates $\forall y\,P(p(y))$ at $x$ and generalizes $x$. Each passes separately. With the original $x$ identified at the ends, the two bounds are $h_x\ge h_y+1$ and $h_y\ge h_x$. The certificate fails wdc even for the true predicate of membership in $I$. Isles's 1981 Example 4 has the compatible path $x\xrightarrow{1}y\xrightarrow{0}w\xrightarrow{1}v$ with weights $0,1,1,2$. In Example 5 the cycle is $y\to w\to x\xrightarrow{1}y$. Isles's 1992 D1 requires $h_u\ge h_b+1$ and $h_b\ge h_u$. An analysis of the set of final formulas alone loses these identifications. [Isles 1981, pp. 124–130](sources/21-isles-1981.md) · [Isles 1992, pp. 471–473](sources/25-isles-1992.md)

For the range axioms use $B(x)=\exists y^2(y=p(x))$. Keep $y$ fixed and compare $x$ at degrees $0,1$ with $x$ at degrees $0,1,2$. Restriction from the larger segment to the smaller is an inclusion. Extension fails at $x=2$ (the name $\alpha_3$). The code even places $p(\alpha_3)=\alpha_4$ in the ambient cut, so both sides denote and the failure is exactly absence from the witness range. The same executable rejects a missing Carnap premise, an unarrived seed synonym, a structural-induction premise with a forbidden arrow, violations of C and E–H, an MP with different slot labels, an overlength tree, and a false closed equality. [1981, pp. 302–306](sources/06-yessenin-volpin-1981.md)

**Q6e.** To evaluate ordinary ungraded axioms in the one universe $U$, put $H=K_j\sqcup D_{\rho-1}$. The family of extensions of set witnesses is exactly $\mathcal P(H)$ by the tag construction. A word in the top layer lies outside $H$ and has no incoming membership. Consequently there are exact instance criteria, independent of a formula search cutoff.

| Axiom | Necessary and sufficient condition for the witness | All parameters |
|---|---|---|
| Pair | Both entries belong to $H$ | Fails at the top |
| Union (flatten the members of members) | Every such member belongs to $H$ | Holds |
| Power | Every subset object of the input, including its coextensive copies, lies in $H$ | Fails at the top. At $\rho=0$ every input fails. At $\rho\ge1$ exactly the inputs in $H$ pass. |
| Separation | The selected members belong to $H$ | Holds for every matrix |
| Replacement | When the functionality antecedent holds, every actual output belongs to $H$ | Holds for all matrices exactly when $j=\rho=0$. Otherwise use a constant top output from a nonempty input. |
| Dedekind Infinity | A set's members admit a bijection with a proper subset | Fails by finite cardinality |

For the global Power test even empty numeric individuals count as subset candidates under the displayed membership definition. At positive top degree a set has a member of degree $\rho-1$ of the set sort. No lower input contains such a member. At degree zero the empty set object $a_0$ itself cannot be collected. For Replacement the constant top output is strictly functional, hence satisfies two-sided functionality as well. It cannot be exchanged for a collectable equivalent since every member of $H$ has incoming incidence. This counterexample has a quantifier-free matrix. A bound on matrix quantifier rank cannot recover the missing schema. [Representation lemma and exact criteria](reviews/astra-zf-1961-1981.md)

The finite-cut calculation gives the following sizes. Entries in a row are for $j=0,\ldots,m$ in order. Pair, ordinary Power and Dedekind Infinity are false throughout, Union and Separation true throughout. The exceptional Replacement cases are the first entries of the rows with $\rho=0$. The degenerate $j=0$ is useful for this axiom calculation. The proof trees use at least the initial numeral. [Computed cuts](reviews/zf_checks.txt) · [Calculation](reviews/zf_finite_checks.py)

| $m$ | $\rho$ | $\lvert U\rvert$ |
|---:|---:|---|
| 0 | 0 | 1 |
| 0 | 1 | 3 |
| 0 | 2 | 15 |
| 1 | 0 | 3, 4 |
| 1 | 1 | 31, 32 |
| 2 | 0 | 7, 8, 9 |
| 2 | 1 | 1,023, 1,024, 1,025 |

**Q6b–c.** In ordinary coding, a transfer of *every* proof of a fixed contradiction to the fragment, a sound interpretation of *every* transferred proof, and falsity of that contradiction in its interpretation together imply $\mathrm{Con}(\mathrm{ZF})$. Gödel II rules out an internal proof of that conjunction under the usual consistency and derivability hypotheses. It does not single out a false lemma. The least caps above refer to one supplied graph. The measured $|U|$ is neither a minimum over all HF assignments to an $\varepsilon$-calculus proof nor a bound $2^{l+50}$ for such assignments. The Kreisel–Ehrenfeucht minimum in Q6c remains a separate optimization problem. [Review and discussion of ordinary coding](reviews/astra-zf-1961-1981.md)

## Finiteness versus proof length (Q7a–c)

Let $T$ be the classical theory obtained by deleting Infinity from the paper's $\mathrm{ZF}^-$. For parameters $c,a_1,\ldots,a_n$ put
$$E_n(c;\vec a)=\forall z\,(z\in c\leftrightarrow z=a_1\lor\cdots\lor z=a_n).$$
Take the target to be $E_n\to\mathrm{Fin}(c)$ with arbitrary parameters. Inconsistency of $T+\mathrm{Inf}$ gives a fixed proof in $T$ of $\neg\mathrm{Inf}$. If $T$ proves $\neg\mathrm{Inf}\to\forall x\,\mathrm{Fin}(x)$, there is then one fixed proof of the universal, of length $K$. The instance at $c$ takes a quantifier axiom and MP. Apply $P\to(Q\to P)$ and MP with $Q=E_n$. The total is $K+4$ formula occurrences for every $n$, or $K+2$ for $\mathrm{Fin}(t_n)$ with a supplied list term. Thus **unbounded minima** for the conditionals imply consistency. The final disjunction contains $n$ equality tests and $n-1$ disjunction signs. A line-count calculus charges one occurrence for a long axiom instance. Charging its symbol length or insisting on a separately built witness changes the problem. [1961, pp. 201–202](sources/03-esenine-volpine-1961.md) · [Reduction with cost conventions](reviews/astra-zf-1961-1981.md)

For Dedekind finiteness the needed bridge is immediate from $\mathrm{Inf}=\exists x\,J(x)$, where $J$ means “equinumerous with a proper part”. For list-finiteness the bridge is global. If $x$ had no listing, take the codes of all listed, linearly ordered subsets of $x$. Their domains and orders are bounded by power sets of $x$ and $x\times x$. Each such code has a unique terminal counting index when indices start at a fixed empty object and use the single-valued successor $u\mapsto\{u\}$. Increasing enumeration forces the same index at each position of the given segment. Replacement collects the terminal indices into $B$. The empty listing gives the first index. Each listed subset omits an element of $x$, so extending that one listing yields the next index in $B$. Successor injects $B$ into a proper part of $B$. This contradicts the global denial of Dedekind Infinity. The argument uses Power, Separation and single-valued Replacement in $T$ and assumes no set of all natural numbers at the outset. A single Dedekind-finite set in a choiceless universe need not have a listing. [Counting-segment definitions and bridge proof](reviews/astra-zf-1961-1981.md)

The reduction uses universal finiteness to obtain short instances. The converse, from uniformly short instances to a universal theorem, is the extra content of a Kreisel-type assertion. The disjunction and the number of arbitrary parameters both vary with $n$. A result for one fixed arithmetic formula $A(S^n0)$ and a particular presentation of arithmetic supplies no uniform line-cost simulation of these proofs in the set language. Naming a sequence as a single parameter instead gives an elementary uniform theorem about its range, with the sequence supplied in its hypothesis. No applicable case of Kreisel's conjecture is established for the explicit family. [Q7b analysis](reviews/astra-zf-1961-1981.md)

For $n$ arbitrary entries, a singleton/binary-union tree has exactly $2n-1$ nodes and balanced union depth $\lceil\log_2 n\rceil$. Sequential adjunction uses $n$ constructor lines. Shared schematic blocks with simultaneous renaming admit doubling-and-adjoining proofs of $\Theta(\log n)$ lines. Each line can at most double the largest block, giving the lower bound for those rules. A supplied finite sequence allows a constant-line application of finite image. A presentation admitting the entire family as a derived axiom schema spends one line per instance. These are different, specified measures. The previously checked tree and shared-block numbers are reproduced below. [Q7c certificates and output](reviews/zf_checks.txt)

| $n$ | 1 | 2 | 3 | 4 | 5 | 8 | 16 | 31 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Tree occurrences | 1 | 3 | 5 | 7 | 9 | 15 | 31 | 61 |
| Union depth | 0 | 1 | 2 | 2 | 3 | 3 | 4 | 5 |
| Shared lines | 1 | 2 | 3 | 3 | 4 | 4 | 5 | 9 |

Page 215 claims a lower bound of roughly $\log_2 l-40$. Its route requires a simultaneous interpretation of short proofs and an argument connecting the special $U$ or $R$ to the explicit-list family. The displayed $l=2^{l_0+k}$ gives $l_0=\log_2 l-k$, with $k\le50$. Neither this identity nor the entered constructor proofs establish the printed lower bound for unrestricted ordinary proofs. The minimum growth in that presentation remains open here.

## The outstanding transfer steps

**Replacement image bound.** A declared output term has a construction and a degree bound. A general unrelativized formula can define a value beyond a proposed candidate layer. Relativizing its output quantifier changes both its image and potentially its functionality antecedent. The finite representation lemma collects every subset of a supplied layer one degree higher. Applying it to arbitrary Replacement requires proof that *all* outputs of the original formula have already been included, with a compatible construction through the whole deduction. The author explicitly leaves the Replacement check to earlier demonstroids on p. 289 and discusses amendments to their arrow format in the appendix. Gandy's objection concerns presupposing closure under precisely such witness-forming functions. The constructor proof here obtains each bound from the displayed term. [1981, pp. 288–289, 309–310](sources/06-yessenin-volpin-1981.md) · [Gandy, §6.2, pp. 140–141](sources/20-gandy-1982.md)

**Range extension and compatible Carnap presentations.** $(\mathrm{Res})$ holds by inclusion. To justify unrestricted $(\mathrm{Ext})$, pp. 303–305 reinterpret an active universal as fulfillability of an r.s.t. whose final Carnap presentation can be extended together with its arrows. One must supply the new instances **and** keep this interpretation compatible with all other uses of the same postulates. Page 305 leaves that joint verification unsettled. Page 306 marks the boundary by a successor with no witness in its old range. Changing all weights and choosing a new universe changes the assignment in which truth is tested. Geiser's nonstandard reading gives an externally infinite object that is internally bounded. It supplies neither a finite enumeration of the new instances nor that compatibility proof. The historical argument also asks for a prototheoretic justification of its identifications. Esenin-Volpin himself calls the construction of finite ranges a consistency half-proof. [1981, pp. 282–283, 303–307](sources/06-yessenin-volpin-1981.md) · [Geiser's classical construction](sources/22-geiser-1974.md)

## Running or extending the deductions

From the repository root, the binary has the following entry points

```sh
cargo run --release --manifest-path kernel/Cargo.toml --bin zf_check
cargo run --release --manifest-path kernel/Cargo.toml --bin zf_check -- --trace
cargo run --release --manifest-path kernel/Cargo.toml --bin zf_check -- --teeth
cargo run --release --manifest-path kernel/Cargo.toml --bin zf_check -- --ed
```

The trace numbers premises before conclusions. In the table's row order the numbers of node comparisons made by explicit collations are 675, 257, 467, 710, 558, 133 and 292. The corresponding counts of line/free-parameter valuations are 164,319, 21, 121, 965, 3,078, 5 and 109. Quantified evaluations take place *inside* each such valuation. These counts exclude computation inside defining predicates from the formula-occurrence measure.

To enter a new tree, use `Proof { f, rule, premises }` and call `check(&config, &proof)`. Terms and formulas are constructor trees with slot indices. The checker verifies arities, sorts, premise order, collation, substitution, bounds and truth. The explicit word enumerator supports queried layers with up to 20 tag positions. It reports larger enumeration demands separately. The ambient cardinality recurrence and individually constructed words work beyond that enumeration limit. [Rust implementation](kernel/src/zf_checks.rs)
