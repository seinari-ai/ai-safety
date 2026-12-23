# Can a Random Label Explain Three Bits Better Than Any Label Recoverable From Two? Zero-Redundancy Obstructions and Support-Geometry Prices for Natural Latents

**Seinari Research** · December 2026

## Abstract

Given a finite random vector $X=(X_1,\dots,X_n)$ and a deletion budget $1\le m<n$, a finite auxiliary label $W$ is evaluated by its conditional total correlation $\mathrm{TC}(X\mid W)=\sum_{i=1}^n H(X_i\mid W)-H(X\mid W)$ (separation error) together with one of two redundancy costs over subsets $D$ of size $m$: the *stochastic redundancy* $r^m_{\mathrm{sto}}(Y)=\max_{|D|=m} I(Y;X_D\mid X_{-D})$ and the *deterministic* (or *reproduction*) *redundancy* $r^m_{\mathrm{det}}(Z)=\max_{|D|=m} H(Z\mid X_{-D})$. Holding separation error at most $\varepsilon$, let $R^m_{\mathrm{sto}}(\varepsilon)$ and $R^m_{\mathrm{det}}(\varepsilon)$ denote the respective infima over all finite output alphabets and all randomized couplings. The natural-latent conjecture of Benson (MAIS Issue #18) asks whether a constant $C=C(n,m)<\infty$, independent of the law and alphabet sizes, satisfies $R^m_{\mathrm{det}}(\varepsilon+C R^m_{\mathrm{sto}}(\varepsilon))\le C R^m_{\mathrm{sto}}(\varepsilon)$ for every $\varepsilon\ge 0$. We refute this conjecture — even with a law-dependent multiplier $C$ — for $n=3$ and $m=1$ using an explicit five-string distribution on $\{0,1\}^3$ and a binary randomized label $W^*$ that achieves $r^1_{\mathrm{sto}}(W^*)=0$ at separation budget $\varepsilon^*=\mathrm{TC}(X\mid W^*)\approx 0.052270\text{ nats}$, while every finite coupling achieving $\mathrm{TC}(X\mid Z)\le\varepsilon^*$ incurs strictly positive reproduction cost $r^1_{\mathrm{det}}(Z)\ge\delta>0$ (quantitatively $R^1_{\mathrm{det}}(\varepsilon^*)>10^{-5}\text{ nats}$). The five-state counterexample, single-column compactness reduction, and refutation for every $C\in\mathbb{R}$ are completely mechanized in Lean 4.33.0 under `--trust=0` using only standard axioms. Beyond the counterexample, we establish the full support-geometry picture: five support atoms are minimal, the zero-redundancy obstruction extends to every deletion budget $1\le m<n-1$, and equality of zero-cost optima still does not guarantee a finite price. For an arbitrary finite law $P$, a dilution theorem identifies the exact infimal price $C(P)=\sup_Y (F-\mathrm{TC}(X\mid Y))/r^m_{\mathrm{sto}}(Y)$ via a fixed Gács–Körner component partition, proves invariance under independent repetition $C(P^s)=C(P)$, and yields an auxiliary-free relative-entropy convexity test. When connected components are visible from single-site readouts, $C(P)$ is finite and governed by relative-entropy factorization; for two variables ($n=2,m=1$), $C(P)=1/(M-1)-1$ exactly, where $M$ is the maximal sum of exponents in the common hypercontractivity ribbon. Finally, we evaluate the exact quantitative scaling on the $2N$-edge alternating cycle and on small-noise binary sources.

## 1. Introduction

Suppose three observers each inspect two of the same three binary variables $X=(X_1,X_2,X_3)$. They seek a shared explanation $W$ that renders the three bits as close to conditionally independent as possible — minimizing the conditional total correlation $\mathrm{TC}(X\mid W)$ — while ensuring that each observer can agree on $W$ without seeing the missing third bit. There are two fundamentally different operational meanings of agreement:

- **Stochastic agreement** ($r^m_{\mathrm{sto}}(Y)=\max_{|D|=m} I(Y;X_D\mid X_{-D})$): seeing the missing coordinates $X_D$ reveals little additional information about the conditional distribution of $Y$ beyond what $X_{-D}$ already determines.
- **Deterministic reproduction** ($r^m_{\mathrm{det}}(Z)=\max_{|D|=m} H(Z\mid X_{-D})$): each observer viewing $X_{-D}$ can actually reproduce the realized value of $Z$ with low residual uncertainty.

Because $H(Z\mid X_{-D})=I(Z;X_D\mid X_{-D})+H(Z\mid X)$, deterministic reproduction strictly dominates stochastic agreement whenever $Z$ uses private randomness after seeing $X$.

In the natural-latents program [Wentworth & Lorell, 2025; Lorell, 2025; Benson, 2026], a central question is whether any good stochastic natural latent can be replaced by a deterministic natural latent with only a constant-factor blowup in error independent of alphabet sizes. When separation and redundancy are combined into a single sum $\mathrm{TC}(X\mid W)+r(W)$, positive alphabet-free bounds hold for $n=2$ [Lorell, 2025] and for all $n\ge 3$ and $1\le m\le n-1$ [Benson, 2026]. However, in [MAIS Issue #18](https://github.com/Math-for-AI-Safety/MAIS/issues/18), Benson posed the sharper *proportional-slack* conjecture: holding the separation cap $\varepsilon\ge 0$ fixed, does there exist $C=C(n,m)<\infty$ such that
$$R^m_{\mathrm{det}}\bigl(\varepsilon + C\,R^m_{\mathrm{sto}}(\varepsilon)\bigr) \;\le\; C\,R^m_{\mathrm{sto}}(\varepsilon) \tag{1}$$
for every finite law $P$ and every $\varepsilon\ge 0$? Here both $R^m_{\mathrm{sto}}(\varepsilon)$ and $R^m_{\mathrm{det}}(\varepsilon)$ optimize over all finite output alphabets and arbitrary randomized couplings with $X$.

### Intuition for the obstruction

At zero stochastic cost ($r^m_{\mathrm{sto}}(Y)=0$), the conditional law $P(Y\mid x)$ must be constant across every pair of strings $x,x'\in\mathrm{supp}(P)$ that agree on some surviving view $X_{-D}$, i.e., within each connected component $K$ of the Hamming-ball-$m$ support graph. A zero-reproduction label ($r^m_{\mathrm{det}}(Z)=0$) must be a deterministic function $L=f(K)$ of that component label. A zero-stochastic-cost label, by contrast, may be any *randomized channel* $Y\leftarrow K$ driven by private randomness.

Take five binary strings on $\{0,1\}^3$: put probability $1/2$ on $000$, probability $1/4$ on $111$, and probability $1/12$ on each of $011,101,110$. Under single-bit deletion ($m=1$), $A=\{000\}$ is isolated while $B=\{011,101,110,111\}$ forms one connected component (every pair $(011,111)$, $(101,111)$, $(110,111)$ agrees on two coordinates). Starting from the deterministic component label $K\in\{A,B\}$, flip $A$ to $B$ with tiny probability $\delta=1/256$ using a private coin to form $W^*$. Because $W^*$ depends only on $K$ and private randomness, every two-bit observer knows the exact conditional distribution of $W^*$, so $r^1_{\mathrm{sto}}(W^*)=0$. Yet remarkably, this rare corruption *strictly decreases* conditional total correlation:
$$\mathrm{TC}(X\mid W^*) \;\approx\; 0.052270\text{ nats} \;<\; \mathrm{TC}(X\mid K) \;\approx\; 0.054615\text{ nats}.$$
Injecting $000$ into group $B$ introduces a *novel joint string* into $B$ — boosting $H(X\mid W^*=B)$ by a steep $(\delta/2)\log(1/\delta)$ term — whereas each individual bit already takes both values $0$ and $1$ inside $B$, so each marginal entropy $H(X_i\mid W^*=B)$ increases by only $O(\delta)$. Since $\mathrm{TC}(X\mid W)=\sum_i H(X_i\mid W)-H(X\mid W)$, total correlation drops. Conversely, any label $Z$ with near-zero reproduction cost must assign almost constant modal labels across every surviving two-bit view, forcing $Z$ close to either $K$ or a constant; both exceed $\varepsilon^*=\mathrm{TC}(X\mid W^*)$, leaving a uniform strictly positive gap $R^1_{\mathrm{det}}(\varepsilon^*)>0$. At $\varepsilon=\varepsilon^*$, the right side of (1) is $0$ for every finite $C$, refuting the conjecture even for law-dependent constants.

### Summary of contributions and formalization boundary

1. **Theorem A (Five-state refutation at zero stochastic cost; mechanized in Lean 4.33.0).** On the five-string law for $n=3,m=1$, $R^1_{\mathrm{sto}}(\varepsilon^*)=0$ while $R^1_{\mathrm{det}}(\varepsilon^*)>0$ over all finite output alphabets and randomized couplings. Every real constant $C$ fails (1) at $\varepsilon=\varepsilon^*$. Quantitatively, $R^1_{\mathrm{det}}(\varepsilon^*)>10^{-5}\text{ nats}$.
2. **Proposition 1 (Minimality, arbitrary $m<n-1$, and equal zero-cost optima).** Every law on at most four support atoms has visible components and finite price; for every $1\le m<n-1$, an explicit $(m+3)$-atom binary law gives the same zero-cost refutation; and an eight-atom law shows that equality of zero-cost optima does not imply a finite price.
3. **Theorem B (Exact law-dependent price, dilution, tensorization, and KL-convexity test).** For any finite law $P$, the infimal multiplier $C(P)$ in (1) equals $\sup_Y (F-\mathrm{TC}(X\mid Y))/r^m_{\mathrm{sto}}(Y)$ (realized by a single zero-cost partition $L=f(K)$), satisfies $C(P^s)=C(P)$ under independent repetition, and holds at level $c$ iff a single probability vector $w$ on deletions certifies a relative-entropy inequality across all distributions $Q$ on $\mathrm{supp}(P)$.
4. **Theorem C (Visible components, entropy expansion, and two-variable hypercontractivity ribbon).** When components are visible in single-site readouts, $C(P)$ is finite and controlled by the relative-entropy factorization constant $\alpha$ of the random fibre-resampling chain. For $n=2,m=1$, $C(P)=1/(M-1)-1$ exactly, where $M$ is the maximal exponent sum in the intersection of component hypercontractivity ribbons, yielding $C=(1-2p)/p$ on the balanced binary bit-flip channel.
5. **Proposition 2 (Sharp cycle and small-noise asymptotics).** On the $2N$-edge alternating cycle at fixed limiting gain $0<d<\log 2$, $R_{\mathrm{det}}(d_N)=(\log 2)/N$ while $R_{\mathrm{sto}}(d_N)\sim A(d)/(8N^2)$, with ratio $\sim (8\log 2/A(d))N$ ($\approx 4.29758\,N$ at the cosine-witness gain $d\approx 0.064638$) and simultaneous price $C_N=4N^2/\pi^2+O(\log N)$. On the binary bit-flip source with $d_p\sim ap$ as $p\downarrow 0$, $R_{\mathrm{sto}}(d_p)\sim ap^2$ while $R_{\mathrm{det}}(d_p)\sim \min(a/\log 2,1/2)\,p\log(1/p)$.

#### Table 1: Formalization boundary and proof map

| Result | Artifact / Section | Verification Status |
| :--- | :--- | :--- |
| Entropy helpers & convexity (`k_nonneg`, `merge`, `bin_merge`, `tc_nonneg`, `soft_nonneg`) | [LatentWitness.lean](LatentWitness.lean) | Mechanized in Lean 4.33.0 (`--trust=0`), standard axioms only |
| Five-state witness & exact integer gaps (`witness_soft`, `budget`, `split_gap`, `const_gap`) | [LatentWitness.lean](LatentWitness.lean), [verify_numbers.py](verify_numbers.py) | Mechanized in Lean 4.33.0 (`--trust=0`); integers independently checked in Python |
| Single-column compactness & Theorem A (`heavy_pos`, `heavy_min`, `light_lb`, `uniform`, `five_state`, `refute`) | [LatentWitness.lean](LatentWitness.lean) | Mechanized in Lean 4.33.0 (`--trust=0`), 1 module, 88 decls, 53 theorems |
| Quantitative bound $R^1_{\mathrm{det}}(\varepsilon^*)>10^{-5}$ | Section 3.4, [verify_numbers.py](verify_numbers.py) | Manuscript proof + 50-digit `Decimal` check |
| Proposition 1 (minimality, $m<n-1$, 8-atom law) | Section 4, [verify_numbers.py](verify_numbers.py) | Manuscript proof; $m=1\dots 5$ checked in Python |
| Theorem B (dilution, $C(P^s)=C(P)$, KL test) | Section 5 | Manuscript proof |
| Theorem C (visible components, entropy expansion, ribbon) | Section 6 | Manuscript proof |
| Proposition 2 (cycle ODE, quadrature, small-noise binary) | Section 7, [verify_numbers.py](verify_numbers.py) | Manuscript proof; quadrature checked in Python |

## 2. Problem Formulation and Zero-Cost Support Geometry

Throughout this paper all logarithms are natural (information is measured in nats), with the convention $0\log 0=0$. Let $X=(X_1,\dots,X_n)$ be a random vector taking values in a finite product alphabet $\mathcal{X}_1\times\dots\times\mathcal{X}_n$ with joint law $P$ and support $\mathrm{supp}(P)=\{x:P(x)>0\}$. Fix an integer deletion budget $1\le m<n$. For each subset $D\subseteq\{1,\dots,n\}$ of cardinality $|D|=m$, write $X_D=(X_i)_{i\in D}$ for the deleted coordinates and $V_D=X_{-D}=(X_i)_{i\notin D}$ for the surviving view.

**Definition 1 (Separation and redundancy costs).** For any finite random variable $W$ jointly distributed with $X$ (with arbitrary coupling and arbitrary finite output alphabet $\mathcal{W}$), define its *separation error* (conditional total correlation [Watanabe, 1960]), *stochastic redundancy*, and *deterministic redundancy* by
$$T(W) := \mathrm{TC}(X\mid W) = \sum_{i=1}^n H(X_i\mid W) - H(X\mid W) \ge 0,$$
$$r^m_{\mathrm{sto}}(W) := \max_{|D|=m} I(W;X_D\mid X_{-D}), \qquad r^m_{\mathrm{det}}(W) := \max_{|D|=m} H(W\mid X_{-D}).$$
For every separation budget $\varepsilon\ge 0$, define the optimal rate curves
$$R^m_{\mathrm{sto}}(\varepsilon) := \inf\{r^m_{\mathrm{sto}}(Y): T(Y)\le\varepsilon\}, \qquad R^m_{\mathrm{det}}(\varepsilon) := \inf\{r^m_{\mathrm{det}}(Z): T(Z)\le\varepsilon\},$$
where both infima range over all finite alphabets $\mathcal{W}$ and all joint distributions on $(X,W)$ with marginal $P$.

Since $H(W\mid X_{-D}) = I(W;X_D\mid X_{-D}) + H(W\mid X) \ge I(W;X_D\mid X_{-D})$, we always have $0\le R^m_{\mathrm{sto}}(\varepsilon)\le R^m_{\mathrm{det}}(\varepsilon)$. Define the *conversion price* of a law $P$ to be
$$C(P) := \inf\bigl\{C\ge 0 : R^m_{\mathrm{det}}(\varepsilon+C R^m_{\mathrm{sto}}(\varepsilon))\le C R^m_{\mathrm{sto}}(\varepsilon)\text{ for all }\varepsilon\ge 0\bigr\} \in [0,\infty].$$

### Zero-cost support graph

Form an undirected graph on $\mathrm{supp}(P)$ by joining two support atoms $x,x'\in\mathrm{supp}(P)$ whenever they agree on some surviving view $V_D$ ($|D|=m$), equivalently whenever their Hamming distance satisfies $d_H(x,x')\le m$. Let $K=K(X)$ denote the connected-component label of $X$ in this graph. This generalizes the Gács–Körner–Witsenhausen common part [Gács & Körner, 1973; Witsenhausen, 1975] from $n=2,m=1$ to general $(n,m)$:

- $r^m_{\mathrm{det}}(Z)=0$ if and only if $Z$ is almost surely a deterministic function of $V_D$ for every $|D|=m$, i.e., $Z$ is constant on every connected component ($Z=f(K)$).
- $r^m_{\mathrm{sto}}(Y)=0$ if and only if $I(Y;X_D\mid V_D)=0$ for every $|D|=m$, meaning the conditional distribution $P(Y\mid x)$ is constant on each fibre of every $V_D$, hence constant on each connected component ($Y\leftarrow K$, i.e., $Y\perp X\mid K$).

Let $F := \min_{L=f(K)} T(L)$ be the minimum separation error over the finitely many deterministic partitions of the component label $K$. For any zero-stochastic-cost channel $Y\leftarrow K$, the chain rule yields the exact identity
$$T(K) - T(Y) = H(K\mid Y) - \sum_{i=1}^n I(K;X_i\mid Y) \qquad (Y\leftarrow K). \tag{2}$$
Indeed, since $Y\perp X\mid K$, we have $H(X\mid Y)=H(X,K\mid Y)-H(K\mid X,Y)=H(X\mid K)+H(K\mid Y)$ (as $K$ is a function of $X$), while $H(X_i\mid Y)=H(X_i\mid K)+I(K;X_i\mid Y)$ because $X_i\perp Y\mid K$. Subtracting the two gives (2).

## 3. Five-State Refutation at Zero Stochastic Cost

### 3.1 Matrix representation and column functionals

Fix $n=3,m=1$ and define the five-string law $P$ on $\{0,1\}^3$ in units of $1/1536$, ordered as $(000,011,101,110,111)$:
$$\mathrm{law} = (768,128,128,128,384), \qquad P(000)=\frac{1}{2},\quad P(011)=P(101)=P(110)=\frac{1}{12},\quad P(111)=\frac{1}{4}.$$
Any finite coupling $J$ of $X$ with a finite label $W\in\{1,\dots,N\}$ is specified by $N$ nonnegative column vectors $w_z=(a_z,b_z,c_z,d_z,e_z)\in\mathbb{R}_{\ge 0}^5$ summing to $\sum_{z=1}^N w_z = \mathrm{law}$.

Define the unnormalized fibre-entropy kernel $k(s,x):=x\log s - x\log x$ (with $k(s,0)=0$) and unnormalized binary entropy $\mathrm{bin}(x,y):=k(x+y,x)+k(x+y,y)$. Three elementary properties (`k_nonneg`, `endpoints`, `merge`, `bin_merge` in [LatentWitness.lean](LatentWitness.lean)):
1. For $0\le x\le s$, $k(s,x)\ge 0$, with equality iff $x=0$ or $x=s$.
2. For $s,t>0$ and $x,y\ge 0$, $k(s,x)+k(t,y)\le k(s+t,x+y)$.
3. Consequently, $\mathrm{bin}(a,b)+\mathrm{bin}(c,d)\le\mathrm{bin}(a+c,b+d)$ for all $a,b,c,d\ge 0$.

For a column $v=(a,b,c,d,e)$ with mass $m=a+b+c+d+e$, its unnormalized total-correlation contribution is
$$\mathrm{tc}(v) := \mathrm{bin}(a+b,c+d+e)+\mathrm{bin}(a+c,b+d+e)+\mathrm{bin}(a+d,b+c+e) - \sum_{u\in\{a,b,c,d,e\}} k(m,u).$$
Expanding the joint entropy by bit 1 cancels $\mathrm{bin}(a+b,c+d+e)$, giving
$$\mathrm{tc}(a,b,c,d,e) = \mathrm{bin}(a+c,b+d+e)+\mathrm{bin}(a+d,b+c+e) - \bigl(\mathrm{bin}(a,b)+\mathrm{bin}(c,d+e)+\mathrm{bin}(d,e)\bigr) \ge 0$$
by two applications of `bin_merge` (`tc_nonneg`).

Each surviving two-bit view $V_i$ (deleting bit $i$) merges $111$ with its unique Hamming-distance-1 neighbour in $\{011,101,110\}$ into a fibre of mass $512$, while $000$ (mass $768$) and the remaining two neighbours (mass $128$ each) form singleton fibres. Thus $1536\,H(W\mid V_i)=\sum_z v_i(w_z)$, where $\mathrm{view}(a,b,c,d,e):=k(768,a)+k(512,b+e)+k(128,c)+k(128,d)$, $v_1(v)=\mathrm{view}(a,b,c,d,e)$, $v_2(v)=\mathrm{view}(a,c,b,d,e)$, $v_3(v)=\mathrm{view}(a,d,b,c,e)$, and $1536\,H(W\mid X)=\sum_z \mathrm{full}(w_z)$ with $\mathrm{full}(v):=k(768,a)+k(128,b)+k(128,c)+k(128,d)+k(384,e)$. Putting $\mathrm{peak}(J):=\max_{i\in\{1,2,3\}}\sum_z v_i(w_z)$,
$$T(J)=\frac{1}{1536}\sum_z\mathrm{tc}(w_z),\qquad r^1_{\mathrm{det}}(J)=\frac{\mathrm{peak}(J)}{1536},\qquad r^1_{\mathrm{sto}}(J)=\frac{\mathrm{peak}(J)-\sum_z\mathrm{full}(w_z)}{1536}.$$
Nonnegativity $r^1_{\mathrm{sto}}(J)\ge 0$ follows from `merge` applied to $k(128,b)+k(384,e)\le k(512,b+e)$ (`soft_nonneg`).

### 3.2 The witness channel and exact integer-power gaps

Define the two-column witness coupling $W^*$ (`witness` in [LatentWitness.lean](LatentWitness.lean)) with columns $w_0^* = (765,0,0,0,0)$ and $w_1^* = (3,128,128,128,384)$. Equivalently, $W^*$ reports $0$ on $000$ with probability $255/256$ and $1$ on $000$ with probability $1/256$, while always reporting $1$ on $B=\{011,101,110,111\}$.

**Lemma 1 (Zero stochastic cost and strict separation gaps; Lean `witness_soft`, `split_gap`, `const_gap`).** *The witness $W^*$ satisfies $r^1_{\mathrm{sto}}(W^*)=0$, $1536\,T(W^*)=\mathrm{tc}(3,128,128,128,384)$, and*
$$\mathrm{tc}(3,128,128,128,384) < \mathrm{tc}(0,128,128,128,384) < \mathrm{tc}(768,128,128,128,384). \tag{3}$$

*Proof.* On $w_0^*$, $v_i(w_0^*)=\mathrm{full}(w_0^*)=k(768,765)$; on $w_1^*$, $b+e=512$ and $b=128,e=384$ fill their fibres completely, so $v_i(w_1^*)=\mathrm{full}(w_1^*)=k(768,3)$. Thus $\mathrm{peak}(W^*)=\sum_z\mathrm{full}(w_z)$ and $r^1_{\mathrm{sto}}(W^*)=0$. Also $\mathrm{tc}(765,0,0,0,0)=0$. Expanding logarithms and exponentiating reduces (3) to the two exact integer inequalities
$$771^{514}\cdot 128^{128}\cdot 3 < 768^{512}\cdot 131^{131}, \qquad 768^{2}\cdot 896^{7} < 1536^{8}\cdot 128,$$
both certified by kernel reduction (`decide +kernel`) in [LatentWitness.lean](LatentWitness.lean) and independently checked in [verify_numbers.py](verify_numbers.py). $\square$

#### Table 2: Exact separation and redundancy values on the five-state law

| Label $W$ | $\mathrm{TC}(X\mid W)$ (nats) | $r^1_{\mathrm{sto}}(W)$ (nats) | $r^1_{\mathrm{det}}(W)$ (nats) |
| :--- | :---: | :---: | :---: |
| Constant label (1 column: $\mathrm{law}$) | $0.723205954968$ | $0$ | $0$ |
| Component label $K$ (columns $A,B$) | $0.054615150852$ | $0$ | $0$ |
| Randomized witness $W^*$ ($\delta=1/256$) | $0.052269676968$ | $0$ | $0.012779730022$ |

### 3.3 Single-column compactness and uniform lower bound

Define the total view charge $\mathrm{charge}(v):=v_1(v)+v_2(v)+v_3(v)$. Dropping nonnegative singleton terms gives
$$k(768,a)+k(512,b+e)+k(512,c+e)+k(512,d+e) \le \mathrm{charge}(v) \tag{4}$$
for all $0\le v\le\mathrm{law}$. Split every column $v$ of any feasible coupling $W$ ($T(W)\le T(W^*)$) by its $111$-mass $e=\mathrm{last}(v)\in[0,384]$:

- **Heavy columns ($e\ge 192$):** Since $\mathrm{tc}(w_z)\ge 0$, feasibility forces $\mathrm{tc}(v)\le\mathrm{tc}(w_1^*)$. On the compact nonempty set $\mathcal{K}=\{0\le v\le\mathrm{law}: e\ge 192,\;\mathrm{tc}(v)\le\mathrm{tc}(w_1^*)\}$, vanishing of $\mathrm{charge}(v)$ forces $b=c=d=128$, $e=384$, and $a\in\{0,768\}$ by (4) and `endpoints` — contradicting Lemma 1. By continuity of $\mathrm{charge}$ on $\mathcal{K}$, there exists $u>0$ such that $\mathrm{charge}(v)\ge u$ on $\mathcal{K}$ (`heavy_min`).
- **Light columns ($e\le 192$):** Here $b+e\le 320$, so $\log(512/(b+e))\ge 1-(b+e)/512\ge 3/8>1/4$, giving $\mathrm{charge}(v)\ge k(512,b+e)\ge (b+e)/4\ge e/4$ (`light_lb`).

With $c:=\min(u/384,1/4)>0$, every column satisfies $\mathrm{charge}(v)\ge c\cdot\mathrm{last}(v)$. Summing over all $z$ and using $\sum_z\mathrm{last}(w_z)=384$ yields $3\,\mathrm{peak}(W)\ge 384c$, hence $r^1_{\mathrm{det}}(W)\ge c/12>0$, independent of label count (`uniform`).

**Theorem A (Five-state zero-redundancy refutation; Lean `five_state`, `refute`).** *For the five-state law $P=(768,128,128,128,384)/1536$ on $\{0,1\}^3$ with deletion budget $m=1$, let $\varepsilon^*=T(W^*)\approx 0.052270\text{ nats}$. Then:*
1. *$\varepsilon^*\ge 0$, $R^1_{\mathrm{sto}}(\varepsilon^*)=0$, and $R^1_{\mathrm{det}}(\varepsilon^*)>0$.*
2. *For every real constant $C\in\mathbb{R}$, the inequality $R^1_{\mathrm{det}}(\varepsilon + C R^1_{\mathrm{sto}}(\varepsilon))\le C R^1_{\mathrm{sto}}(\varepsilon)$ fails at $\varepsilon=\varepsilon^*$.*

### 3.4 Explicit quantitative lower bound

By (2), the mislabeled mass $\delta/2$ ($\delta=1/256$) contributes at least $(\delta/2)\log(1/\delta)$ to $H(K\mid W^*)$, while comparing $P(X_i\mid W^*=B)$ to $P(X_i\mid K=B)=(1/6,5/6)$ upper bounds each $I(K;X_i\mid W^*)$ by $(\delta/2)\log 6$. Thus
$$T(K)-T(W^*) \ge \frac{\delta}{2}\bigl(\log(1/\delta)-3\log 6\bigr) = \frac{\log(256/216)}{512} \approx 3.3183\times 10^{-4}\text{ nats}.$$
By the Small-Cost Lemma (Section 5), any coupling $Z$ with $r^1_{\mathrm{det}}(Z)\le u=10^{-5}<1/24$ satisfies
$$F-T(Z) \le 2u(1+\log 12)+h(u)+u\log 5 \approx 2.1092\times 10^{-4}\text{ nats} < \frac{\log(256/216)}{512},$$
establishing $R^1_{\mathrm{det}}(\varepsilon^*)>10^{-5}\text{ nats}$.

## 4. Minimality, General Deletion Budgets, and Equal Zero-Cost Optima

Call the connected components of $\mathrm{supp}(P)$ *visible* if there exist single-site functions $U_i=u_i(X_i)$, each constant within every component, whose tuple $(U_1,\dots,U_n)$ determines $K$. Under visibility, $\sum_i I(K;X_i\mid Y)\ge\sum_i H(U_i\mid Y)\ge H(K\mid Y)$, so (2) implies $T(Y)\ge T(K)$ for all $Y\leftarrow K$, and Theorem C gives $C(P)<\infty$. Visibility always holds when $\mathrm{supp}(P)$ is connected or when $m=n-1$.

**Proposition 1 (Support minimality, general $m<n-1$, and equal zero-cost optima).**
1. *Five support atoms are minimal.* Every finite law $P$ with $|\mathrm{supp}(P)|\le 4$ has visible connected components for every $1\le m<n$, hence $C(P)<\infty$.
2. *Extension to every $1\le m<n-1$.* For every $n\ge 3$ and $1\le m<n-1$, put $k=m+2\le n$, pad $n-k$ coordinates by constants, and assign on $\{0,1\}^k$ mass $1/2$ to $0^k$, mass $1/4$ to $1^k$, and mass $1/(4k)$ to each of the $k$ weight-$(k-1)$ neighbours of $1^k$. Flipping $0^k\mapsto B$ with any $0<\delta<(2k)^{-k}$ yields a binary witness $W^*$ with $r^m_{\mathrm{sto}}(W^*)=0$, $T(W^*)<T(K)=F$, and $R^m_{\mathrm{det}}(T(W^*))>0$, so $C(P)=\infty$.
3. *Equal zero-cost optima do not force a finite price.* For $n=3,m=1$, take $B=\{011,101,110,111\}$ with conditional masses $(1/6,1/6,1/6,1/2)$ and $A=\{000,002,022,222\}$ with conditional masses $(1/6,1/6,1/6,1/2)$, each component having mass $1/2$. Then $\inf_{r^1_{\mathrm{sto}}(Y)=0} T(Y)=\inf_{r^1_{\mathrm{det}}(Z)=0} T(Z)=T(K)$, yet $C(P)=\infty$.

*Proof.* (1) Singletons use all sites; one component uses none. For one pair plus singletons, drop the $\le m$ sites varying on the pair; no cross-component pair agrees on the remaining sites. For two pairs, some site has disjoint symbol sets, else the expected Hamming distance between uniform draws from the two pairs is at most half the sum of their internal distances ($\le m$), creating a cross-component edge. For a triple and a singleton $s$, pick a centre $x_0$ of the triple adjacent to both other triple members $x_1,x_2$, at distance $d=d_H(x_0,s)>m$. Any neighbour matching $s$ on $a$ of those $d$ sites has distance $\le d+m-2a$, forcing $2a<d$; hence $x_1$ and $x_2$ cannot cover all $d$ sites, leaving an identifying coordinate. (2) Cross-component distances are $\ge m+1$, Pinsker gives $\sum_{i=1}^k I(K;X_i)>\log 2$, and the reference-law bound gives $T(K)-T(W^*)\ge (\delta/2)(\log(1/\delta)-k\log(2k))>0$. (3) On the eight-atom law, each site takes value $2$ only in $A$ and $1$ only in $B$ with conditional probability $\ge 1/2$, so thinning nonzero readouts yields $I(K;X_i\mid Y)\ge\frac{1}{2}H(K\mid Y)$ and $T(Y)\ge T(K)$ for all $Y\leftarrow K$. Flipping $000\mapsto B$ with probability $\delta$ (moved mass $q=\delta/12$) incurs $r^1_{\mathrm{sto}}(Y_\delta)\le I(X;Y_\delta\mid K)=\frac{1}{2}h(\delta/6)-\frac{1}{12}h(\delta)=O(q)$ while $T(K)-T(Y_\delta)\ge q\log(1/q)-O(q)$, forcing $C(P)=\infty$ by Theorem B. $\square$

## 5. Exact Law-Dependent Price, Dilution, Tensorization, and KL-Convexity

**Lemma 2 (Small-Cost Lemma).** *Fix a finite law $P$ and deletion budget $1\le m<n$. Uniformly over all finite output alphabets, as $u\downarrow 0$, every coupling $Z$ with $r^m_{\mathrm{det}}(Z)\le u$ satisfies $r^m_{\mathrm{sto}}(Z)=o_P(u)$ and $F-T(Z)\le u+o_P(u)$.*

*Proof.* Set $p=\min_{x\in\mathrm{supp}(P)}P(x)>0$. On each positive view $v$ of $V_D$, modal disagreement $e_v=1-\max_z P(z\mid V_D=v)\le H(Z\mid V_D=v)\le u/P(v)$, so on every constituent atom $x$, the error is $\le u/p$. For $u<p/2$, modes match across all edges and define a partition $L=f(K)$ with $q=\mathbb{P}(Z\neq L)\le u$. Conditioning on $X$ gives $u\ge H(Z\mid X)\ge q\log(p/q)$, forcing $q=o_P(u)$. Bounding nonmodal terms by $q\log(1/p)$ and modal terms by $q$ yields $r^m_{\mathrm{sto}}(Z)\le I(X;Z\mid L)\le q(1+\log(1/p))=o_P(u)$. Fano gives $H(L\mid Z)\le h(q)+q\log|\mathrm{supp}(P)|\le u+O_P(q)$, and $F-T(Z)\le T(L)-T(Z)\le (n-1)I(X;Z\mid L)+H(L\mid Z)\le u+o_P(u)$. $\square$

**Theorem B (Exact price, dilution, tensorization, and KL-convexity certificate).** *Let $P$ be any finite law on $X=(X_1,\dots,X_n)$ and $1\le m<n$, and let $L$ be any partition of $K$ attaining $F=\min_{L'=f(K)} T(L')$.*
1. *Dilution identity:*
$$C(P) = \inf\bigl\{S\ge 0 : F - T(Y)\le S\,r^m_{\mathrm{sto}}(Y)\text{ for all finite couplings }Y\bigr\}. \tag{5}$$
*Whenever $C(P)<\infty$, the single fixed partition $L$ certifies (1) at $C=C(P)$ for every $\varepsilon\ge 0$.*
2. *Tensorization:* *For any integer $s\ge 1$, grouping $s$ independent copies coordinatewise gives $C(P^s)=C(P)$ (including $\infty$).*
3. *Auxiliary-free KL-convexity test:* *For $x$ in block $l$ of $L$, set $P_l=P(\cdot\mid L=l)$, $v(x)=\log\bigl(P_l(x)/\prod_i P_{l,i}(x_i)\bigr)$, and $d_D(Q)=D(Q\|P)-D(Q_{V_D}\|P_{V_D})$. Then $C(P)\le c<\infty$ iff there exists a probability vector $w=(w_D)_{|D|=m}$ such that*
$$\mathbb{E}_Q[v] - \mathrm{TC}(Q) \le c\sum_{|D|=m} w_D\, d_D(Q) \qquad\text{for every probability law }Q\text{ on }\mathrm{supp}(P). \tag{6}$$

*Proof.* (1) Sufficiency follows by using $L$ in (1). For necessity, time-share any $Y$ at rate $t$ with $L$ at rate $1-t$ (including the branch bit), obtaining $T(Y_t)=F-t(F-T(Y))$ and $r^m_{\mathrm{sto}}(Y_t)=t r^m_{\mathrm{sto}}(Y)$. Applying (1) gives $Z_t$ with $r^m_{\mathrm{det}}(Z_t)\le C t r^m_{\mathrm{sto}}(Y)+t^2$ and $T(Z_t)\le F-t(F-T(Y))+C t r^m_{\mathrm{sto}}(Y)$. Lemma 2 first yields $F-T(Y)\le 2C r^m_{\mathrm{sto}}(Y)$ universally; applying that bound back to $Z_t$ sharpens $F-T(Z_t)\le 2C r^m_{\mathrm{sto}}(Z_t)=o_P(t)$ and dividing by $t\downarrow 0$ yields $F-T(Y)\le C r^m_{\mathrm{sto}}(Y)$. (2) From any grouped label $Y$, form $U=(J,Y,X^{<J})$ with uniform $J\in\{1,\dots,s\}$ to obtain $s T(U)\le T_s(Y)$ and $s r^m_{\mathrm{sto}}(U)\le r_s(Y)$ by the chain rule, while $F_s\ge (s-1)G+F$ where $G=\inf_{r_{\mathrm{sto}}=0}T$; pairing one arbitrary coupling with $s-1$ copies of $L$ gives the reverse bound. (3) Averaging (6) over $Q=P(\cdot\mid Y)$ gives $F-T(Y)\le c r^m_{\mathrm{sto}}(Y)$. Conversely, separating the convex set of attainable vectors $(F-T(Y)-c I(Y;X_D\mid V_D))_D$ from the positive orthant gives weights $w_D$ whose function $g(Q)=\mathrm{TC}(Q)+c\sum_D w_D d_D(Q)$ has lower convex envelope $F$ at $P$; a supporting affine minorant $\mathbb{E}_Q[a]\le g(Q)$ touching each $P_l$ matches directional derivatives $\mathbb{E}_{\Delta Q}[v]$ on each block face, forcing $a=v$. $\square$

## 6. Visible Components, Entropy Expansion, and Two-Variable Ribbons

When components are visible, appending $K$ to $Y$ preserves $r^m_{\mathrm{sto}}$ and weakly lowers $T(Y)$, so $F=T(K)$ and (6) reduces to testing
$$\sum_{i=1}^n D_i - D \le c\sum_{|J|=m} w_J(D - D_{V_J}) \qquad\text{for all components }k\text{ and }Q\ll P_k, \tag{7}$$
where $D=D(Q\|P_k)$, $D_i=D(Q_i\|P_{k,i})$, $D_{V_J}=D(Q_{V_J}\|P_{k,V_J})$. Define the relative-entropy factorization constant $\alpha:=\inf_{|\mathrm{comp}(k)|>1}\inf_{Q\neq P_k} \mathrm{avg}_{|J|=m}(D-D_{V_J})/D$ and the fibre-resampling spectral gap $\gamma:=\inf_{|\mathrm{comp}(k)|>1}\inf_{\mathrm{Var}(f)>0}\mathrm{avg}_{|J|=m}\mathbb{E}[\mathrm{Var}(f\mid V_J)]/\mathrm{Var}(f)$.

**Theorem C (Visible components, entropy expansion, and two-variable ribbon).** *Suppose $P$ has visible components and at least one nonsingleton component (if all are singletons, $C(P)=0$). Let $p_*=\min_{k,x\in k} P_k(x)>0$.*
1. *Entropy factorization bounds:* $\alpha>0$ and $C(P)\le (n-1)/\alpha<\infty$. When $m=n-1$,
$$\frac{n-1}{n\alpha}-1 \le C(P) \le \frac{n-1}{\alpha}-n,$$
*with the upper bound exact whenever $P$ is invariant under a transitive site-permutation group.*
2. *Spectral comparison:* $\frac{\gamma}{2(2+\log(1/p_*))} \le \alpha \le \gamma$, *and the $\log(1/p_*)$ factor is necessary: for $A\sim\mathrm{Bern}(s)$ copied to $B$ except refreshed independently from $\mathrm{Bern}(s)$ with probability $a$ ($0<s\le a\le 1/2$), $\gamma=a/2$ while $C(P)\ge \frac{\log(1/s)}{-\log(1-a+as)}-1=\Theta(\log(1/p_*)/\gamma)$.*
3. *Exact two-variable ribbon formula:* *For $n=2,m=1$ with $(A,B)$, set $R_k=\{(\lambda,\mu)\in[0,1]^2:\lambda D_A+\mu D_B\le D\;\forall Q\ll P_k\}$ and $M=\max\{\lambda+\mu:(\lambda,\mu)\in\bigcap_k R_k\}$. Then $C(P)=\frac{1}{M-1}-1$ exactly, and $\frac{1}{2\alpha}-1\le C(P)\le\frac{1}{\alpha}-2$. On the balanced binary bit-flip channel $B=A\oplus\mathrm{Bern}(p)$ ($0<p\le 1/2$), $C(P)=(1-2p)/p$ exactly.*

*Proof.* (1) Data processing $D_i\le D$ with uniform $w_J$ yields $C(P)\le (n-1)/\alpha$; at $m=n-1$, $\sum_i D_i-D=(n-1)D-\sum_{|J|=n-1}(D-D_{V_J})$ gives the two-sided bracket. (2) With $f=\sqrt{dQ/dP_k}$, KL dominates squared Hellinger on each fibre ($D-D_{V_J}\ge\mathbb{E}[\mathrm{Var}(f\mid V_J)]$) and the second-derivative bound on $x^2\log x^2-x^2+1$ on $[0,1/\sqrt{p_*}]$ gives $D\le 2(2+\log(1/p_*))\mathrm{Var}(f)$; quadratic expansion of $1+tg$ gives $\alpha\le\gamma$; testing $Q=\delta_{11}$ yields the necessity example. (3) Rearranging (7) yields exponents $(\frac{1+cw_A}{1+c},\frac{1+cw_B}{1+c})$ summing to $1+\frac{1}{1+c}$, giving $C(P)=\frac{1}{M-1}-1$. On $B=A\oplus\mathrm{Bern}(p)$, the hypercontractivity ribbon [Kamath & Anantharam, 2012; Anantharam et al., 2014] attains $M=2/(1+\rho)=1/(1-p)$ with $\rho=1-2p$, hence $C(P)=(1-2p)/p$. $\square$

## 7. Quantitative Scaling on Cycles and Small-Noise Binary Sources

For $n=2,m=1$ with $E=(X,B)$, write separation gain $G(W):=I(X;B)-I(X;B\mid W)$, infimal costs $R_s(d),R_d(d)$ at $G\ge d$, and $F_d(r):=\sup\{G(Z):r_{\mathrm{det}}(Z)\le r\}$.

**Proposition 2 (Alternating cycle, small-noise binary channel, and general deletion budgets).**
1. *$2N$-edge alternating cycle:* Let $X\sim\mathrm{Unif}(\mathbb{Z}_N)$ and $B=X+U\pmod N$ for an independent fair bit $U$. For any target $d_N\to d\in(0,\log 2)$,
$$R_d(d_N)=\frac{\log 2}{N}\;(\text{large }N),\qquad R_s(d_N)\sim\frac{A(d)}{8N^2},\qquad \frac{R_d(d_N)}{R_s(d_N)}\sim\frac{8\log 2}{A(d)}\,N,$$
where $A(d)=\min\{\int_0^1 f'^2 : f\ge 0\text{ periodic},\;\int_0^1 f^2=1,\;\int_0^1 f^2\log f^2=d\}$ is attained by a unique positive periodic orbit of $y''+y\log y^2=0$ up to translation. Uniformly for $0<Nr<\log 2$, $F_d(r)=[h^{-1}(Nr)/N][\log(N/2)+O(h^{-1}(Nr))]$. Over all separation targets simultaneously, $C_N=4N^2/\pi^2+O(\log N)$.
2. *Small-noise binary channel:* For $X\sim\mathrm{Bern}(1/2)$ and $B=X\oplus\mathrm{Bern}(p)$ as $p\downarrow 0$ with $d_p\sim ap$ ($a>0$), $R_s(d_p)\sim ap^2$, $R_d(d_p)\sim\min(a/\log 2,1/2)\,p\log(1/p)$, and $F_d(r)\sim (\log 2)h^{-1}(2r)/2$ for $0<r<h(p)/2$.
3. *Arbitrary deletion budget $1\le m<n$:* Replicating $X$ $k$ times and $B$ $\ell$ times ($1\le k,\ell\le m$, $m<k+\ell\le n$) with $n-k-\ell$ constants preserves both redundancy costs and scales gain by $b=k+\ell-1$, transferring both laws with $d$ replaced by $d/b$.

*Proof sketch.* (1) Below $r=(\log 2)/N$, concavity of $h$ forces modal disagreement across edges below $1/N$, trapping all vertex modes at one label $w_0$ with exception mass $q\le h^{-1}(Nr)/N$ and $G\le q\log(N/2)+O(Nq^2)$, matched by single-edge tagging; at $r=(\log 2)/N$, coloring a consecutive odd-length arc attains gain $\to\log 2$. On the stochastic side, Hellinger contraction $\frac{1}{2}[\mathrm{KL}(q\|u)+\mathrm{KL}(q\|v)]\ge 1-\sum\sqrt{uv}$ plus piecewise-linear interpolation gives $2M^2 r_s\ge A(d)-o(1)$ uniformly in alphabet size, matched by cyclic-shift sampling of the smooth positive optimizer. The sharp circle log-Sobolev inequality [Ghang, Martin, & Waruhiu, 2014] sets the threshold $\lambda>2\pi^2$, and positivity of the Taylor series of $Q''$ proves strict period monotonicity of $y''+y\log y^2=0$, yielding unique orbits and $C_N=4N^2/\pi^2+O(\log N)$. (2) Binary hypercontractivity gives $r_s\ge pG/(1-2p)$, matched by $\pm\delta$ diagonal biases; modal disagreement $<p$ below $h(p)/2$ gives the deterministic rate. (3) No $m$-deletion can erase both blocks simultaneously, preserving both redundancies while multiplying $G$ by $b=k+\ell-1$. $\square$

#### Table 3: Exact quadrature parameters for the $2N$-edge alternating cycle

| Quantity (at cosine-witness gain $d=1-\frac{\sqrt{3}}{2}+\log\frac{1+\sqrt{3}/2}{2}$) | Value |
| :--- | :---: |
| Limiting separation gain $d$ | $0.0646381320$ nats |
| Oscillator turning points $(a,b)$ | $(0.733552912,\,1.244199116)$ |
| Oscillator period $T=\sqrt{\lambda}$ | $4.493917965$ |
| Cosine witness scaled cost $N^2 S_{\cos}=\pi^2(1-\sqrt{3}/2)/2$ | $0.661138132$ |
| Optimal scaled stochastic cost $N^2 R_s(d_N)\to A(d)/8$ | $0.161287776$ |
| Asymptotic deterministic-to-stochastic ratio $R_d(d_N)/R_s(d_N)$ | $4.29758\,N$ |
| Simultaneous price over all targets $C_N$ | $4N^2/\pi^2+O(\log N)$ |

## 8. Relation to Prior Work, Scope, and Limitations

- **Proportional slack versus combined error.** Theorem A resolves the proportional-slack conjecture of [MAIS Issue #18](https://github.com/Math-for-AI-Safety/MAIS/issues/18). It is fully consistent with the positive combined-error theorems of [Lorell, 2025] ($n=2$) and [Benson, 2026] ($n\ge 3,1\le m\le n-1$), which charge against $\mathrm{TC}(X\mid Y)+r^m_{\mathrm{sto}}(Y)$ rather than $R^m_{\mathrm{sto}}(\varepsilon)$ alone.
- **Common information and hypercontractivity.** For $n=2,m=1$, our coordinates project the tension region of [Prabhakaran & Prabhakaran, 2014], interpolating between [Gács & Körner, 1973; Witsenhausen, 1975] and [Wyner, 1975]; Theorem B identifies $C(P)$ as a supporting slope at the zero-cost endpoint, and Theorem C connects it to hypercontractivity ribbons [Kamath & Anantharam, 2012; Anantharam et al., 2014; Beigi & Gohari, 2015, 2016] and block factorization of relative entropy [Caputo & Parisi, 2021].
- **Scope and limitations.** All results assume finite discrete laws and finite output alphabets in exact Shannon entropy (nats); finite-sample estimation error is outside scope. Lean 4.33.0 (`--trust=0`) mechanizes Theorem A in full (88 declarations, 53 theorems, standard axioms only), while Propositions 1–2 and Theorems B–C are proved in the manuscript with numerical checks in [verify_numbers.py](verify_numbers.py).

## References

- V. Anantharam, A. Gohari, S. Kamath, and C. Nair (2014). *On hypercontractivity and a data processing inequality.* IEEE ISIT 2014, pp. 3022–3026. [doi:10.1109/isit.2014.6875389](https://doi.org/10.1109/isit.2014.6875389)
- S. Beigi and A. Gohari (2015). *On the duality of additivity and tensorization.* [arXiv:1502.00827](https://arxiv.org/abs/1502.00827)
- S. Beigi and A. Gohari (2016). *Phi-entropic measures of correlation.* [arXiv:1611.01335](https://arxiv.org/abs/1611.01335)
- S. Benson (2026). *Proposed problem: ($\exists$ Stochastic Natural Latent) Implies ($\exists$ Deterministic Natural Latent)?* [MAIS Issue #18](https://github.com/Math-for-AI-Safety/MAIS/issues/18)
- S. Benson (2026). *general_stoch_to_det.* [GitHub](https://github.com/satchlj/general_stoch_to_det)
- P. Caputo and D. Parisi (2021). *Block factorization of the relative entropy via spatial mixing.* Commun. Math. Phys. 388:793–818. [doi:10.1007/s00220-021-04237-1](https://doi.org/10.1007/s00220-021-04237-1)
- P. Gács and J. Körner (1973). *Common information is far less than mutual information.* Problems of Control and Information Theory 2(2):149–162. [PDF](https://www.cs.bu.edu/faculty/gacs/papers/commoninf.pdf)
- W. Ghang, Z. Martin, and S. Waruhiu (2014). *The sharp log-Sobolev inequality on a compact interval.* Involve 7(2):181–186. [arXiv:1208.5548](https://arxiv.org/abs/1208.5548)
- S. Kamath and V. Anantharam (2012). *Non-interactive simulation of joint distributions: The Hirschfeld–Gebelein–Rényi maximal correlation and the hypercontractivity ribbon.* 50th Annual Allerton Conference, pp. 1057–1064. [doi:10.1109/allerton.2012.6483335](https://doi.org/10.1109/allerton.2012.6483335)
- D. Lorell (2025). *Redux: Stochastic natural latent implies deterministic natural latent.* [LessWrong](https://www.lesswrong.com/posts/TgboJpeN95bs84odk/redux-stochastic-natural-latent-implies-deterministic)
- V. M. Prabhakaran and M. M. Prabhakaran (2014). *Assisted common information with an application to secure two-party sampling.* IEEE Trans. Inf. Theory 60(6):3413–3434. [doi:10.1109/tit.2014.2316011](https://doi.org/10.1109/tit.2014.2316011), [arXiv:1206.1282](https://arxiv.org/abs/1206.1282)
- S. Watanabe (1960). *Information theoretical analysis of multivariate correlation.* IBM J. Res. Dev. 4(1):66–82. [doi:10.1147/rd.41.0066](https://doi.org/10.1147/rd.41.0066)
- J. Wentworth and D. Lorell (2025). *$500 bounty problem: Are approximately deterministic natural latents equivalent to approximately stochastic natural latents?* [LessWrong](https://www.lesswrong.com/posts/e9KwDDdAxborNSuCd/usd500-bounty-problem-are-approximately-deterministic)
- H. S. Witsenhausen (1975). *On sequences of pairs of dependent random variables.* SIAM J. Appl. Math. 28(1):100–113. [doi:10.1137/0128010](https://doi.org/10.1137/0128010)
- A. D. Wyner (1975). *The common information of two dependent random variables.* IEEE Trans. Inf. Theory 21(2):163–179. [doi:10.1109/TIT.1975.1055346](https://doi.org/10.1109/TIT.1975.1055346)
