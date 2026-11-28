# Many-series partial terms and the Solovay cut

Sorting exponentiation out of the short series blocks all three direct translations. **Sorting alone does not protect shortness.** With ordinary arithmetic on a second series, ungraded successor on the first, and a total successor-preserving identification, the original 124-line cut derives a contradiction. Its two-sorted derivation takes 351 checked lines. Grading changes the successor theorem itself and admits finite models even with total numerical inclusion.

The executable regenerates the original proof DAGs and checks the three experiments. Run `cargo run --manifest-path kernel/Cargo.toml --bin mspt_check -- --teeth` on a build host. The legacy binary is selectable with `--bin feasnum-kernel`. [Kernel](kernel/src/mspt.rs) · [Proofs and countermodels](kernel/src/bin/mspt_check.rs)

## The judgement and its interpretation

A slot carries a series in a finite poset containing $K<N$. Syntactic sort and designation are separate. Each series has an initial segment $[0,M]$. Successor, addition, multiplication, and the two power constructors return their ordinary values when all operands designate and the result fits the destination. A power of a $K$ input lands in a longer series. Inclusion identifies values through a specified frontier, by default the entire source. The evaluator uses exact naturals and checks the exponent against the destination's bit length before constructing a power. Equality and order require both operands to designate. [1961, pp. 202–207](sources/03-esenine-volpine-1961.md) · [Arithmetic specification](CALCULUS.md)

A proof line carries a formula, open hypotheses and an arrow multiset. AllE and ExI require a preceding proof of $E(t)$ and record the bound slot $x\to t$. Substitution must be free for the slot. MP adds generator multiplicities, including both uses of a shared predecessor. The joined generators present their closure under substitution. For example, $v\to S(w), w\to y, y\to S(x)$ generates $v\to SS(x)$. Membership of a given composite is decidable by saturation up to its term size. Each composition containing the substituted slot is at least as large as either input term. This also handles mutual aliases without enumerating infinitely many histories. [1981, pp. 276–282](sources/06-yessenin-volpin-1981.md)

Discharge uses Tarjan's strongly connected components. A variable at constructor depth $d$ in an arrow requires $w(\mathrm{out})\ge w(\mathrm{in})+d$. A positive edge inside a component makes these inequalities inconsistent. Otherwise the component order gives their least solution above the declared grades. On $K$, degree is the event index. For a binary constructor we take the maximum input index. At $M_K\ge4$, neither addition nor multiplication qualifies as a general unit-growth constructor in an arrow, since both send $(2,2)$ to 4. They remain available in guarded formulas. [1981, pp. 287–291](reviews/astra-zf-1961-1981.md)

In **Strict**, a $K$ slot ranges over the whole segment. In **Graded**, it ranges over $[0,m+w(x)]$. Graded discharge also checks that each substitution maps its entire input range into its destination range. Positive arithmetic is monotone on a downward-closed domain, so a designated value at the top tuple suffices. Closed witnesses can raise a component's minimum grade. In Strict, the definedness premise allows a substitution to be partial. Every reachable sequent is then evaluated with the same final ranges and its own hypotheses. A finite Carnap rule checks a proof for each successive numeral in its final range. Closed computation certifies positive arithmetic atoms. General finite quantifiers can require exhaustive enumeration. [Graded finite-range semantics](sources/50-hanikova-2026-eberl-mycielski.md)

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

A line is a reachable rule instance in the proof DAG. The last two columns minimize $M_K$ for the displayed certificate, first at the displayed base and then also varying the base. In both searches the input grades and long-series horizons stay fixed.

| Judgement | Lines | $m$ | $\max w$ | Min $M_K$ at $m$ | Min $M_K$ over bases |
|---|---:|---:|---:|---:|---:|
| Isles Example 4, two successors | 21 | 3 | 2 | 5 | 2 |
| Commutativity of a defined sum | 2 | 3 | 0 | 3 | 0 |
| Reassociation of a defined triple sum | 2 | 3 | 0 | 3 | 0 |
| Monotonicity with a defined upper sum | 3 | 3 | 0 | 3 | 0 |
| Even or odd on $K_4=[0,8]$ | 37 | 4 | 4 | 8 | 8 |
| Power, strict increase, two-level tower | 61 | 11 | 0 | 11 | 11 |

**Two successors.** Two separately bound copies of successor existence supply $y\to Sx$ and $v\to Sw$. Applying the second at the first witness gives $w\to y$. Two existential eliminations discharge their case hypotheses. The result is $\forall x^0\exists y^1\exists v^2(y=Sx\land v=Sy)$ with weights $(0,1,1,2)$ on $(x,y,w,v)$. At input 3 the witnesses must be 4 and 5. Isles also studies a one-stroke ceiling that would reject precisely this composition. [Isles 1981, Example 4](sources/21-isles-1981.md)

**Addition.** From $E(a+b)$ derive $a+b=b+a$. From $E((a+b)+c)$ derive $(a+b)+c=a+(b+c)$. The conversion compares multisets of additive leaves. All leaves designate by strictness, and nonnegativity bounds every intermediate sum by the designated total. For $a\le b,E(b+c)\vdash a+c\le b+c$, the order certificate cancels leaves in $(b+c)+a=(a+c)+b$ in the metatheoretic integers. Thus the proposed lower sum fits whenever the upper one fits. These certificates work on every initial segment and introduce no substitution arrows.

**Parity.** Even means $\exists q\,(x=q+q)$ and odd means $\exists q\,(x=S(q+q))$. Each input $n=0,\ldots,8$ uses a computed equality, designation of $\lfloor n/2\rfloor$, guarded ExI and disjunction introduction. One Carnap rule joins the nine cases. All quotient witnesses fit $[0,4]$. The same construction at horizon $h$ takes $4(h+1)+1$ lines when the quotient range includes $\lfloor h/2\rfloor$.

**Powers.** For every $x\in[0,11]$, prove $E_{N_0}(2^x)$, $S_{N_0}(\iota x)\le 2^x$, and $E_{N_1}(2^{\iota(2^x)})$ with arrived inclusions. Three positive ground atoms and two conjunctions per input precede the final Carnap inference. At $x=11$ the first power is 2048. Its power overflows $N_0=[0,2^{1024}]$ and equals the last event of $N_1=[0,2^{2048}]$. For general $K=[0,h]$, the two power bounds are $2^h$ and $2^{2^h}$. The evaluator also checks the failing case $M_K=1025$, $M_{N_0}=2^{1024}$. Shortness holds there while $2^{1025}$ exceeds the first long horizon.

## Finite consistency and its boundary

Strict admits a single ordinary finite model with partial successor and shortness. Graded admits a common finite model for the lines of each admissible deduction. Fix the final grades, choose $m+W\le M_K<\theta$, allow room for the designated operations, and check every finite presentation at its assigned range. Under these conditions, guarded substitution preserves truth by substitution of a designated in-range value. Semi-closure composes, MP preserves truth in the joined assignment, and finite Carnap exhausts its domain. A closed absurdity cannot pass. With fixed numerical $\theta$, wdc alone gives **no** bound $m+W<\theta$. A chain of $\theta$ successor arrows is acyclic and consumes all that headroom. Uniform shortness at every unrestricted grade with total inclusion would therefore be false. This finite-model argument establishes consistency for the stated horizons and makes no finite-model completeness claim for LPT.

The four executable mutations isolate different obligations. Unguarded AllE loses designation at $S_K3$. A unit-cost $K$ power sends 2 to 4 beyond the allowed next index 3. At a real MP, retaining only one right-hand side for a slot erases a distinct dependency and would generalize successor to its own finite range. Merely deduplicating identical arrows would change accounting while preserving the cycle's support. Finally $\forall x^0(x\le1)$ holds on $[0,1]$ and its unrestricted extension fails at 2. The root rejects reuse of the two-case Carnap proof on the enlarged range. [1981, pp. 302–306](sources/06-yessenin-volpin-1981.md)
