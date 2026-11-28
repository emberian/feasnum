# Many-series partial terms and the Solovay cut

Sorting exponentiation out of the short series blocks all three direct translations. **Sorting alone does not protect shortness.** With ordinary arithmetic on a second series, ungraded successor on the first, and a total successor-preserving identification, the original 124-line cut derives a contradiction. Its two-sorted derivation takes 351 checked lines. Grading changes the successor theorem itself and admits finite models even with total numerical inclusion.

The executable regenerates the original proof DAGs and checks the three experiments. Run `cargo run --manifest-path kernel/Cargo.toml --bin mspt_check -- --teeth` on a build host. The legacy binary is selectable with `--bin feasnum-kernel`. Every count below is printed by that run; the outputs are [`replay/mspt_check.txt`](replay/mspt_check.txt) and [`replay/mspt_check-teeth.txt`](replay/mspt_check-teeth.txt). [Kernel](kernel/src/mspt.rs) · [Proofs and countermodels](kernel/src/bin/mspt_check.rs)

## The judgement and its interpretation

A slot carries a series in a finite poset containing $K<N$. Syntactic sort and designation are separate. Each series has an initial segment $[0,M]$. Successor, addition, multiplication, and the two power constructors return their ordinary values when all operands designate and the result fits the destination. A power of a $K$ input lands in a longer series. Inclusion identifies values through a specified frontier, by default the entire source. The evaluator uses exact naturals and checks the exponent against the destination's bit length before constructing a power. Equality and order require both operands to designate. [1961, pp. 202–207](sources/03-esenine-volpine-1961.md) · [Arithmetic specification](CALCULUS.md)

A proof line carries a formula, open hypotheses and an arrow multiset. AllE and ExI require a preceding proof of $E(t)$ and record the bound slot $x\to t$. Substitution must be free for the slot. MP adds generator multiplicities, including both uses of a shared predecessor. The joined generators present their closure under substitution. For example, $v\to S(w), w\to y, y\to S(x)$ generates $v\to SS(x)$. Membership of a given composite is decidable by saturation up to its term size. Each composition containing the substituted slot is at least as large as either input term. This also handles mutual aliases without enumerating infinitely many histories. [1981, pp. 276–282](sources/06-yessenin-volpin-1981.md)

Discharge uses Tarjan's strongly connected components. A variable at constructor depth $d$ in an arrow requires $w(\mathrm{out})\ge w(\mathrm{in})+d$. A positive edge inside a component makes these inequalities inconsistent. Otherwise the component order gives their least solution above the declared grades. On $K$, degree is the event index. For a binary constructor we take the maximum input index. At $M_K\ge4$, neither addition nor multiplication qualifies as a general unit-growth constructor in an arrow, since both send $(2,2)$ to 4. They remain available in guarded formulas. [1981, pp. 287–291](reviews/astra-zf-1961-1981.md)

In **Strict**, a $K$ slot ranges over the whole segment. In **Graded**, it ranges over $[0,m+w(x)]$. Graded discharge also checks that each substitution maps its entire input range into its destination range. Positive arithmetic is monotone on a downward-closed domain, so a designated value at the top tuple suffices. Closed witnesses can raise a component's minimum grade. In Strict, the definedness premise allows a substitution to be partial. Every reachable sequent is then evaluated with the same final ranges and its own hypotheses. A finite Carnap rule checks a proof for each successive numeral in its final range. Closed computation certifies positive arithmetic atoms. General finite quantifiers can require exhaustive enumeration. [Graded finite-range semantics](sources/50-hanikova-2026-eberl-mycielski.md)

Two things in this list are not local rules and carry obligations of their own.

*Shortness is an axiom schema.* `Rule::Short(x, t)` writes $\neg\exists x{:}K\,(\iota x =_N t)$ for any closed $N$ term $t$. It is a hypothesis of the theory under study, like $\neg F(\theta)$ in $T_1[\theta]$, and it is false whenever $t$ denotes a value that $\iota$ reaches: at $t=0$ it contradicts $\iota(0)=0$. The proof builder accepts every instance. What confines it is the model check, which refuses a `Short` line unless $t$ evaluates to the model's $\theta$, with $M_K<\theta\le M_N$ required of every model. A proof that has not been checked against a stage carries shortness as an unverified assumption.

*The evaluator decides quantified designation at one endpoint.* `Model::truth` reads $\forall x\,E(t)$ as $E(t)$ at the top of $x$'s range and $\exists x\,E(t)$ as $E(t)$ at $0$. This is exact because every term constructor of the present signature ($S$, $+$, $\cdot$, $2^{\,\cdot}$, $\iota$) is monotone with a downward-closed domain, so the inputs at which a composite denotes form an initial segment. It is a property of the signature, not something the evaluator verifies: a predecessor, a cut-off subtraction or any partial inverse would make the shortcut wrong. `Model::holds_enumerated` evaluates without the shortcut; the teeth compare the two on a probe of every constructor (the probe list is an exhaustive match, so a new constructor does not compile without one), and debug builds compare them at every use on ranges up to 64.

## A. Pure $K$, in source order

Use $(h,n)=(2,10)$, so $\theta=2^{2^{10}}$. Translate $F(t)$ to $E_K(t)$, ordinary variables and sums into $K$, and powers of $K$ inputs into $N$. Walk reachable source lines in creation order, entering the translated rules and guards until one fails. For the sort column, check formation independently of previous failures. Entries are one-based and coincide in the stored and reachable orders at the reported steps. [Original proof builders](kernel/src/derivations.rs)

| Source proof | First failure on $K=[0,0]$ | First failure on $K=[0,3]$ | First ill-sorted formula |
|---|---|---|---|
| Two cuts, 124 lines | 2, Step0 | 2, Step0 | 7, SuccExp0 |
| Ferrante–Rackoff, 513 lines | 2, Step0 | 2, Step0 | 7, SuccExp0 |
| Solovay truth-value graph, 1,223 lines | 7, AllE at $S_K0$ | 25, classical reductio | 133, assumption $\Psi_1(cx1\_0,cv1\_0)$ |

Take $M_N=\theta=2^{1024}$ and total numerical inclusion on the arrived $K$ events. The executable checks zero, shortness, the finite $K$ operation tables and their strict interpretation. At $x=M_K$, $E_K(x)$ holds and $E_K(S_Kx)$ is false. In the singleton model the graph already lacks the guard needed to specialize reflexivity at $S_K0$. With four events its line 25 uses classical reductio for $0=0\to E_K(zs0)$. Variable designation and implication introduction prove that very instance constructively. Replacing the inference exposes the graph's false Step0 on **line 27**. The failure at 25 is a rule failure. A two-world intuitionistic countermodel to general reductio lets $S_K0$ first arrive at the second world, so the first forces $\neg\neg E_K(S_K0)$ while $E_K(S_K0)$ is still unforced.

SuccExp0 requires $S_K y =_K y+_K 2^0$. The graph selector at line 133 contains $ws0 =_K ys0+_K 2^{cx1\_0}$. In both cases the power occupies a $K$ argument position but has sort $N$. An ill-sorted expression has no model truth value. Even replacing $2^0$ by the local numeral $S_K0$ leaves a false obligation at $y=3$, because $3+_K1$ is undefined. The reviewer's proposed obstruction is real, and the literal proofs meet earlier ones.

## B. Routing through the traditional series

Let $F(y)=\exists k:K\,(\iota k=_N y)$ and grant total successor on $K$, total $N$ arithmetic, and a total map preserving zero and successor. The witness $0_K$ gives $F(0_N)$. Eliminate $F(y)$ at fresh $k$. The grants give $E_K(S_Kk)$ and $\iota(S_Kk)=S_N(\iota k)=S_Ny$. Introduce $F(S_Ny)$ with witness $S_Kk$ and discharge the case. This derives Step0. Equality transitivity transports a witness along $a=b$, giving Cong0. The argument needs no injectivity.

The executable expands $F$ throughout all 124 reachable lines and checks the result in the existing natural-deduction kernel. Sorts are relativized there. Universal elimination supplies designation proofs for every $N$ substitution and existential introduction pairs each $K$ witness with its guard. Only SuccExp0, ExpStep, ZeroAdd, ExpCong on ordinary $N$ and the shortness hypothesis transfer from the source theory. The image's zero, step, and congruence are derived. Each conclusion matches the translated source formula. The reachable target proof has 351 lines and closes absurdity with no hypotheses. This experiment uses the ungraded rules. Its finite-model comparison reinstates the root range checks.

Concretely, put $I_0=F$ and $I_{j+1}(u)=\forall y:N\,(I_j(y)\to I_j(y+2^u))$. To advance a lifted cut, apply its hypothesis twice and rewrite $(y+2^u)+2^u=y+2^{Su}$. At $y=0$, $I_{j+1}(u)$ and $I_j(0)$ give $I_j(2^u)$. Two lifts, ten successors and two descents give $F(2^{1024})$ against shortness.

For a graded witness write $F_r(y)=\exists k^r(\iota k=y)$. Successor now gives $F_r(y)\to F_{r+1}(S_Ny)$. The cut needs the same $F$ on both sides. Identifying the witness ranges in $v\to S_Ku$ adds the reverse dependency and forces $w(u)\ge w(u)+1$. With $K_0=[0,2]$, $K_1=[0,3]$ and total inclusion, $F_0(2)$ and $F_1(3)$ hold while $F_0(3)$ fails. This separates the valid semi-closed step from Step0. Restrict inclusion to $[0,1]$ and even $E_K(S_K1)$ fails to give $F_1(2)$. A partial identification requires guarding the homomorphism equation itself, because unconditional strict equality would establish designation of $\iota(S_Kk)$. Partial inclusion can block the route on its own, but ungraded total successor on a nonempty finite initial segment is still impossible. The same endpoint obstruction applies to unrestricted Trad on finite $N$. [1961, pp. 203–205](sources/03-esenine-volpine-1961.md) · [1970, p. 9 fn.](sources/05-yessenin-volpin-1970.md) · [1981, pp. 280–282](sources/06-yessenin-volpin-1981.md)

## C. Arithmetic with grades

Lines count reachable rule instances in the proof DAG. Arrows count generator occurrences with multiplicity at the root, so reusing a proof line can reuse its entire arrow text. The last two columns minimize $M_K$ for the same certificate, first at the displayed base and then also varying the base. The proof lengths below are measured upper bounds.

| Judgement | Lines | Arrows | $m$ | $\max w$ | Min $M_K$ at $m$ | Min $M_K$ over bases |
|---|---:|---:|---:|---:|---:|---:|
| Isles Example 4, two successors | 21 | 6 | 3 | 2 | 5 | 2 |
| Even or odd on $K_4=[0,8]$ | 37 | 9 | 4 | 4 | 8 | 8 |
| Power, strict increase, two-level tower | 61 | 0 | 11 | 0 | 11 | 11 |

**Two successors.** Two separately bound copies of successor existence supply $y\to Sx$ and $v\to Sw$. Applying the second at the first witness gives $w\to y$. Two existential eliminations discharge their case hypotheses. The result is $\forall x^0\exists y^1\exists v^2(y=Sx\land v=Sy)$ with weights $(0,1,1,2)$ on $(x,y,w,v)$. At input 3 the witnesses must be 4 and 5. Isles also studies a one-stroke ceiling that would reject precisely this composition. [Isles 1981, Example 4](sources/21-isles-1981.md)

**Sequential and parallel reuse.** Start each proof with an input $x_0$ at grade zero and use $k$ instances of graded successor. Each instance contributes one AllE and one ExI arrow. The chain proves $\forall x_0\exists x_k\,(x_k=S^k x_0)$. Each fresh successor consumes the previous witness, and EqSubst transports its existential along the preceding equation. The parallel proof instantiates one shared theorem $k$ times at $x_0$ and conjoins the $k$ existential claims. The table uses $m=3$.

| $k$ | Arrows in each | Chain lines | Chain $\max w$ | Chain min $M_K$ | Parallel lines | Parallel $\max w$ | Parallel min $M_K$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 7 | 1 | 4 | 7 | 1 | 4 |
| 2 | 4 | 16 | 2 | 5 | 9 | 1 | 4 |
| 4 | 8 | 34 | 4 | 7 | 13 | 1 | 4 |
| 8 | 16 | 70 | 8 | 11 | 21 | 1 | 4 |

The chain has $9k-2$ lines. Its $k$ strict dependencies force witness grades $1,\ldots,k$, and the top input $m$ requires $m+k$. The parallel family has $2k+5$ lines. All output witnesses can use grade 1 and the same endpoint $m+1$. Design 1 charges proof-stream bytes for additional rule records in either construction. MSPT also records every substitution, while its required horizon measures the longest dependent succession. [Design 1](DESIGNS.md)

**Partial Peano arithmetic.** The six local rules (`AddZero`, `AddSucc`, `SuccAddR`, `LeRefl`, `LeStep`, `LeCases`) hold in every finite initial-segment stage under strict equality and order (checked on paper against the evaluator in [`reviews/grok-wave2-audit.md`](reviews/grok-wave2-audit.md) §3.1; each use is also evaluated in its stage by the model check). The primitive addition equations are $a+0=a$ from $E(a)$ and $a+S(b)=S(a+b)$ from designation of either side. In an initial segment either guard implies that both operands designate and $a+b+1$ fits. Strict equality therefore supplies designation of the opposite side. The guard $E(a+b)$ alone fails at $a=M_K,b=0$. The local order rules introduce $a\le a$ from $E(a)$ and extend $a\le b$ to $a\le S(b)$ given $E(S(b))$. Their elimination rule reads $a\le0$ as $a=0$, and splits $a\le S(b)$ into $a\le b$ or $a=S(b)$. The split follows from discreteness at the upper endpoint. Monotonicity uses it to reason from its order hypothesis.

Holding $m=3$ fixed gives the following costs. On $K_0=[0,3]$ every row has $\max w=0$ and minimum $M_K=3$. On $K_1=[0,4]$ every row has $\max w=1$ and minimum $M_K=4$. Those minima also hold when varying the base with the certificate and input grades fixed. At horizon 4 addition already violates the unit-growth condition for arrow constructors at $(2,2)$.

| Checked sequent | $K_0$ lines | $K_0$ arrows | $K_1$ lines | $K_1$ arrows |
|---|---:|---:|---:|---:|
| $E(b)\vdash 0+b=b$ | 123 | 1 | 180 | 1 |
| $E(S(a)+b)\vdash S(a)+b=S(a+b)$ | 178 | 2 | 268 | 2 |
| $E(a+b)\vdash a+b=b+a$ | 391 | 153 | 564 | 475 |
| $E((a+b)+c)\vdash(a+b)+c=a+(b+c)$ | 237 | 1 | 370 | 1 |
| $a\le b, E(b+c)\vdash a+c\le b+c$ | 292 | 49 | 416 | 81 |

All five addition certificates have **zero Ground lines**, checked on the reachable DAG. For left zero, left successor and reassociation, Carnap varies one slot over the input range. The proof generator unfolds the right-hand numeral one Peano equation at a time. Subterms extracts the guard inside the enclosing expression and EqSubst transports the strict equality through that expression. Folding the other side from the common expression constructs its designation. For instance, at $c=2$ both sides of associativity reduce to $S(S(a+b))$ with $a,b$ still free.

Commutativity uses the left-zero lemma in its base case. Given $E(a+S(n))$, the recursion equation supplies $E(a+n)$ for the preceding case. Substitution changes $S(a+n)$ to $S(n+a)$, and the already proved left-successor equation folds this to $S(n)+a$. Monotonicity takes Carnap cases in the upper endpoint $b$. At $b=S(n)$ the equality branch follows by reflexivity and substitution. In the $a\le n$ branch, the left-successor lemma extracts $E(n+c)$ and $E(S(n+c))$ from $E(S(n)+c)$. The preceding case gives $a+c\le n+c$, then LeStep and substitution give $a+c\le S(n)+c$.

Checking the four-case certificates with $m=2$ and input grade 1 gives the same lines, arrow counts and minimum horizon, now with $\max w=1$. The successor equations consume headroom supplied by their guards. Carnap pays for the number of cases and specialization pays for the arithmetic lemmas.

**Parity.** Even means $\exists q\,(x=q+q)$ and odd means $\exists q\,(x=S(q+q))$. Each input $n=0,\ldots,8$ uses a computed equality, designation of $\lfloor n/2\rfloor$, guarded ExI and disjunction introduction. One Carnap rule joins the nine cases. All quotient witnesses fit $[0,4]$. The same construction at horizon $h$ takes $4(h+1)+1$ lines when the quotient range includes $\lfloor h/2\rfloor$.

**Powers.** For every $x\in[0,11]$, prove $E_{N_0}(2^x)$, $S_{N_0}(\iota x)\le 2^x$, and $E_{N_1}(2^{\iota(2^x)})$ with arrived inclusions. Three positive ground atoms and two conjunctions per input precede the final Carnap inference. At $x=11$ the first power is 2048. Its power overflows $N_0=[0,2^{1024}]$ and equals the last event of $N_1=[0,2^{2048}]$. For general $K=[0,h]$, the two power bounds are $2^h$ and $2^{2^h}$. The evaluator also checks the failing case $M_K=1025$, $M_{N_0}=2^{1024}$. Shortness holds there while $2^{1025}$ exceeds the first long horizon.

## Finite consistency and its boundary

Strict admits a single ordinary finite model with partial successor and shortness. Graded admits a common finite model for the lines of each admissible deduction. Fix the final grades, choose $m+W\le M_K<\theta$, allow room for the designated operations, and check every finite presentation at its assigned range. Under these conditions, guarded substitution preserves truth by substitution of a designated in-range value. Semi-closure composes, MP preserves truth in the joined assignment, and finite Carnap exhausts its domain. A closed absurdity cannot pass. With fixed numerical $\theta$, wdc alone gives **no** bound $m+W<\theta$. A chain of $\theta$ successor arrows is acyclic and consumes all that headroom. Uniform shortness at every unrestricted grade with total inclusion would therefore be false. This finite-model argument establishes consistency for the stated horizons and makes no finite-model completeness claim for LPT.

The executable checks these failures. Unguarded AllE loses designation at $S_K3$. A unit-cost $K$ power sends 2 to 4 beyond the allowed next index 3. At a real MP, retaining only one right-hand side for a slot erases a distinct dependency and would generalize successor to its own finite range. Deduplicating identical arrows changes accounting while preserving the cycle's support. Unrestricted range extension fails when $\forall x^0(x\le1)$ on $[0,1]$ is extended to include 2. Shortness at the term $0$ is admitted by the proof builder and refused by the model check. The endpoint shortcut agrees with enumeration on 324 quantified designation checks over four small stages with partial inclusion. [1981, pp. 302–306](sources/06-yessenin-volpin-1981.md)

**Closed-witness escape.** Set $m=0$, $M_K=1$. A ground proof of $0=0$ and a one-case Carnap rule prove $\forall x^0(x=0)$, and $S(0)$ designates in the ambient model. AllE at $S(0)$ records $x\to S(0)$ with no variable dependency. The witness value 1 forces $w(x)\ge1$. Rechecking the original universal at this grade rejects its case list on line 2 because $x=1$ is missing. Ignoring the closed arrow would give the false conclusion $S(0)=0$ from two individually valid premises.
