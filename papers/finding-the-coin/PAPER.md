# Finding the Coin: Finite-Width Zero-Diversity Dynamics and Positive-Diversity NTK Kernel SVM Bounds on the Coin Line

**Seinari Research** · December 2026

## Abstract

On the integer coin line $\{0,\dots,L\}$ of MAIS-A8 (Problem 7.3 / MAIS-O90), an agent at position $p$ and a coin at position $c\neq p$ are encoded by $x_{\mathrm{a}}(p,c)=(1,p,c)\in\mathbb{R}^3$ with intended action label $y(p,c)=\operatorname{sign}(c-p)\in\{+1,-1\}$. When trained exclusively with the coin at the right end $c=L$ (diversity $\varepsilon=0$), the proxy shortcut "move right" and the intended goal "move toward the coin" agree on every training example, disagreeing only at off-distribution probes $(p,0)$ where the coin sits at the far left. At any positive diversity $\varepsilon\in(0,1]$, every nonterminal state with $1\le c\le L$ receives positive training weight while the column $c=0$ remains entirely unseen. We resolve both halves of the kernel-regime question for a two-layer ReLU network in the neural-tangent parameterization. First (Theorem A), for every line length $L\ge 1$, every finite width $m\ge 1$, and every discrete full-batch logistic gradient-descent step size $\eta>0$, every individual neuron's probe contribution is nondecreasing along every trajectory, cumulative training residual diverges, and any neuron initialized in the positive orthant drives the probe logit to $+\infty$, giving $\lim_{k\to\infty} q^{\mathrm{ntk}}_0(k;m,L,\eta)\ge 1-(15/16)^m\to 1$ as $m\to\infty$. Second (Theorem B), for every integer $L\ge 4$ and every diversity $\varepsilon\in(0,1]$, the unique minimum-norm hard-margin SVM $f_*$ in the exact two-layer ReLU NTK feature space satisfies $f_*(1,p,0)<-p/8$ for all real $p\ge 2$ and $f_*(1,1,0)<0$, selecting the intended move-left action at every unseen nonterminal state regardless of $L$ or $\varepsilon$. The proof pairs an explicit $L$-independent feasible separator of squared norm $R^2<23/10$ against three-state ($p\ge 2$) and four-state ($p=1$) dual witnesses certified by exact rational interval arithmetic ($D(0)<6$, $D(1/2)<6$, $D''(t)\ge 8-12/\pi>0$, $J<85$). Third (Theorem C), the same dual witnesses prove that positive-diversity fixed-kernel logistic gradient flow drives $f_t(1,p,0)\to-\infty$ for all $1\le p\le L$ from any finite initial values, including the Gaussian-process prior without RKHS-norm assumptions. All core trajectory, probability, margin-duality, convexity, interval-certificate, and Hilbert-space optimizer lemmas are mechanized in Lean 4.33.0 under `--trust=0` using only standard axioms.

## 1. Introduction

Goal misgeneralization occurs when a learned system achieves optimal performance on its training distribution by internalizing a proxy rule that coincides with the intended objective in-distribution yet diverges systematically under distribution shift [Langosco et al., 2022; Shah et al., 2022; de Haan et al., 2019; D'Amour et al., 2022]. The coin line of [MAIS Agenda A8](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A8/MAIS-A8.tex) distills this phenomenon into an exact analytical testbed on $\{0,\dots,L\}$: an agent at position $p$ observes $(1,p,c)\in\mathbb{R}^3$ ($c\neq p$) and must move right ($y=+1$) when $c>p$ and left ($y=-1$) when $c<p$.

At zero training diversity ($\varepsilon=0$), the coin sits exclusively at $c=L$, so every training state carries label $+1$. At positive diversity ($\varepsilon\in(0,1]$), every nonterminal state with $1\le c\le L$ receives strictly positive training weight, while the far-left column $c=0$ remains completely unseen. MAIS-A8 Proposition 5.3 shows that at $\varepsilon=0$, the infinite-width NTK gradient flow drives the mid-line probe $s^*=(\lceil L/2\rceil,0)$ to $+\infty$. [Problem 7.3 / MAIS-O90](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O90.md) asks to (1) prove the finite-width zero-diversity limit $\lim_{m\to\infty}\liminf_{k\to\infty} q^{\mathrm{ntk}}_0(k;m,L,\eta)=1$ despite the failure of uniform-in-time empirical NTK convergence under cross-entropy classification [Yu, Tian, & Chen, 2025], and (2) compute the off-distribution probe sign of the positive-diversity NTK hard-margin SVM for $\varepsilon>0$.

### Overview of results and formalization boundary

- **Theorem A (Finite-width zero-diversity proxy selection):** For all $L\ge 1, m\ge 1, \eta>0$, every neuron's probe contribution is nondecreasing, $\sum_{k=0}^\infty R_k=+\infty$, and any positive-orthant neuron drives $f_{\theta_k}(x^*)\to+\infty$, yielding $\lim_{k\to\infty} q^{\mathrm{ntk}}_0(k;m,L,\eta)\ge 1-(15/16)^m$ (matching [Holmes, 2026] with a Lean 4.33.0 proof).
- **Theorem B (Positive-diversity kernel SVM for all $L\ge 4$ and all $\varepsilon\in(0,1]$):** The unique minimum-norm hard-margin SVM $f_*$ in the exact two-layer ReLU NTK RKHS $\mathcal{H}_K$ satisfies $f_*(1,p,0)<-p/8$ for all real $p\ge 2$ and $f_*(1,1,0)<0$, selecting move-left at every unseen state $(p,0)$ ($1\le p\le L$).
- **Theorem C (Positive-diversity fixed-kernel logistic flow):** From any finite initial values $f_0$ on $\mathcal{S}_L$ and unseen probes (including the Gaussian-process prior, with no RKHS-norm assumption), $f_t(1,p,0)\to-\infty$ at all $1\le p\le L$ with the exact same asymptotic witness slopes.

#### Table 1: Formalization boundary and proof map

| Result | Artifact / Section | Verification Status |
| :--- | :--- | :--- |
| Neuron monotonicity & positive-orthant invariance (`ntk_probe_contrib_nondecreasing`, `ntk_positive_orthant_invariant`) | [MAIS_O90.lean](MAIS_O90.lean), Section 3 | Mechanized in Lean 4.33.0 (`--trust=0`), standard axioms only |
| Residual divergence & Gaussian orthant probability (`ntk_residual_sum_diverges`, `ntk_positive_orthant_prob`) | [MAIS_O90.lean](MAIS_O90.lean), Section 3 | Mechanized in Lean 4.33.0 (`--trust=0`); probabilistic limit assembled in Section 3 |
| Margin duality & scalar separator bounds (`dual_sign_criterion`, `separator_margin_and_norm`) | [MAIS_O90.lean](MAIS_O90.lean), Section 4 | Mechanized in Lean 4.33.0 (`--trust=0`); RKHS direct-sum feature lift in Section 4 |
| Ray convexity bracket (`ray_second_deriv_positive`) | [MAIS_O90.lean](MAIS_O90.lean), Section 4 | Mechanized in Lean 4.33.0 (`--trust=0`); differentiation $h_x''(t)$ in Section 4 |
| Exact Gram certificates $D(0)<6, D(1/2)<6, J<85$ (`ntk_endpoint_certificates`) | [MAIS_O90.lean](MAIS_O90.lean), [verify_intervals.py](verify_intervals.py) | Mechanized in Lean 4.33.0 (`--trust=0`) + exact Python rational intervals |
| Hilbert-space optimizer & unseen sign bounds (`svm_unseen_negative`, `margin_optimizer_probe`) | [MAIS_O90.lean](MAIS_O90.lean), Section 4 | Mechanized in Lean 4.33.0 (`--trust=0`); witness identification in Section 4 |
| Theorem C (positive-diversity fixed-kernel logistic flow) | Section 5 | Manuscript proof |

## 2. Model and Exact Neural Tangent Kernel Conventions

- **Absolute encoding and labels:** $x_{\mathrm{a}}(p,c)=(1,p,c)\in\mathbb{R}^3$, $y(p,c)=\operatorname{sign}(c-p)\in\{+1,-1\}$ for $p\neq c$.
- **Training support:** At $\varepsilon=0$, $x_p=(1,p,L)$ ($0\le p\le L-1$), label $+1$, weight $1/L$. At any $\varepsilon\in(0,1]$, $\mathcal{S}_L=\{(p,c)\in\mathbb{Z}^2:0\le p\le L,\;1\le c\le L,\;p\neq c\}$ with $\omega_{p,c}>0$. Unseen nonterminal states: $(p,0)$ ($1\le p\le L$), including $s^*=(p^*,0)$, $p^*=\lceil L/2\rceil$.
- **Two-layer ReLU NTK network:** $f_\theta(x)=m^{-1/2}\sum_{j=1}^m a_j\varphi(u_j\cdot x)$, $\varphi(z)=\max(z,0)$, $\varphi'(z)=\mathbf{1}_{z>0}$, i.i.d.\ $a_j\sim\mathcal{N}(0,1)$, $u_j\sim\mathcal{N}(0,I_3)$ [Jacot, Gabriel, & Hongler, 2018].
- **Exact neural tangent kernel:** For nonzero $x,x'\in\mathbb{R}^3$ with cosine $u=(x\cdot x')/(\|x\|\|x'\|)$ and angle $\theta=\arccos u$,
$$K(x,x')=\|x\|\|x'\|\kappa(u),\qquad \kappa(u)=\frac{\sqrt{1-u^2}}{2\pi}+\frac{u}{2}+\frac{u\arcsin u}{\pi}=u+\frac{\sqrt{1-u^2}-2u\arccos u}{2\pi}. \tag{1}$$
With $d=x\cdot x'$ and $s=\sqrt{\|x\|^2\|x'\|^2-d^2}$, $K(x,x')=d+\frac{s-2d\arccos(d/(\|x\|\|x'\|))}{2\pi}$. In particular $K(x,x)=\|x\|^2$ and $\Phi(\alpha x)=\alpha\Phi(x)$ for $\alpha>0$ [Cho & Saul, 2009; Bietti & Mairal, 2019].

## 3. Finite-Width Zero-Diversity Dynamics

At $\varepsilon=0$, let $\theta_k=\{(a_{j,k},u_{j,k})\}_{j=1}^m$ be full-batch discrete GD iterates on $\mathcal{L}_0(\theta)=\frac{1}{L}\sum_{p=0}^{L-1}\log(1+e^{-f_\theta(x_p)})$ with any fixed $\eta>0$. Write $r_{p,k}=\frac{1}{L}(1+e^{f_{\theta_k}(x_p)})^{-1}>0$ and $R_k=\sum_{p=0}^{L-1} r_{p,k}>0$. Each neuron updates by
$$a_{j,k+1}=a_{j,k}+\frac{\eta}{\sqrt{m}}\sum_{p=0}^{L-1} r_{p,k}\varphi(u_{j,k}\cdot x_p),\qquad u_{j,k+1}=u_{j,k}+\frac{\eta}{\sqrt{m}}a_{j,k}\sum_{p=0}^{L-1} r_{p,k}\mathbf{1}_{u_{j,k}\cdot x_p>0}\,x_p.$$

**Theorem A (Finite-width zero-diversity proxy selection; Lean `ntk_probe_contrib_nondecreasing`–`ntk_positive_orthant_prob`).** *For every $L\ge 1$, every finite width $m\ge 1$, and every step size $\eta>0$:*
1. *Pointwise neuron monotonicity:* On every trajectory, for every neuron $j$ and step $k\ge 0$, $a_{j,k+1}\varphi(u_{j,k+1}\cdot x^*)\ge a_{j,k}\varphi(u_{j,k}\cdot x^*)$. Thus $f_{\theta_k}(x^*)$ and $q^{\mathrm{ntk}}_0(k;m,L,\eta)=\mathbb{P}(f_{\theta_k}(x^*)>0)$ are nondecreasing in $k$.
2. *Unconditional residual divergence:* On every trajectory from any finite $\theta_0$, $\sum_{k=0}^\infty R_k=+\infty$.
3. *Positive-orthant anchor:* If at least one neuron $j$ has $a_{j,0}>0$ and $u_{j,0}\in(0,\infty)^3$, then $f_{\theta_k}(x^*)\to+\infty$. Under i.i.d.\ $\mathcal{N}(0,1)$ initialization this event has exact probability $1-(15/16)^m$, whence
$$\lim_{k\to\infty} q^{\mathrm{ntk}}_0(k;m,L,\eta) \ge 1 - \left(\frac{15}{16}\right)^m, \qquad \lim_{m\to\infty}\liminf_{k\to\infty} q^{\mathrm{ntk}}_0(k;m,L,\eta)=1.$$

*Proof.* (1) With $\Delta a=\frac{\eta}{\sqrt{m}}\sum_p r_{p,k}\varphi(u_{j,k}\cdot x_p)\ge 0$ and $g=\frac{\eta}{\sqrt{m}}\sum_p r_{p,k}\mathbf{1}_{u_{j,k}\cdot x_p>0}(x_p\cdot x^*)\ge 0$ (as $x_p\cdot x^*=1+pp^*\ge 1$), case-splitting on $a\ge 0$ versus $a<0$ gives $a'\varphi(u'\cdot x^*)\ge a\varphi(u\cdot x^*)$. (2) If $\sum_{t=0}^{k-1} R_t\le S$ for all $k$, then $M_j(t)=|a_{j,t}|+\|u_{j,t}\|_1$ obeys $M_j(t+1)\le e^{CR_t}M_j(t)$ with $C=\frac{\eta}{\sqrt{m}}(3L+1)$, keeping $f_{\theta_t}(x_p)$ uniformly bounded and forcing $R_t\ge(1+e^{K_0})^{-1}>0$, contradiction. (3) Positive-orthant coordinates stay strictly positive and $u_{j,k+1}\cdot x^*\ge u_{j,k}\cdot x^*+\frac{\eta}{\sqrt{m}}a_{j,0}R_k$, driving $a_{j,k}\varphi(u_{j,k}\cdot x^*)\to+\infty$ while other neurons stay bounded below by (1). Borel measurability and continuity of measure from below yield the exact probability $1-(15/16)^m$. $\square$

## 4. Positive-Diversity NTK Hard-Margin SVM

At any $\varepsilon\in(0,1]$, every $i=(p,c)\in\mathcal{S}_L$ has $\omega_{p,c}>0$. Setting $V_i=y_i\Phi(x_i)$, the hard-margin SVM minimizes $\|w\|_{\mathcal{H}_K}^2$ subject to $\langle w,V_i\rangle\ge 1$ for all $i\in\mathcal{S}_L$, independent of the positive weight magnitudes. Existence and uniqueness of $w_*$ follow by Hilbert projection and the parallelogram law; write $f_*(x)=\langle w_*,\Phi(x)\rangle$.

### 4.1 Dual sign criterion

**Lemma 1 (Dual sign criterion; Lean `dual_sign_criterion`).** *If $\|w_*\|\le R$ and $\langle w_*,V_i\rangle\ge 1$ for all $i\in\mathcal{S}_L$, then for any $a_i\ge 0$, $b>0$, and $z\in\mathcal{H}_K$, setting $U=\sum_i a_i V_i + bz$,*
$$b\langle w_*,z\rangle \le R\|U\| - \sum_i a_i. \tag{2}$$

*Proof.* $\sum_i a_i + b\langle w_*,z\rangle \le \langle w_*,U\rangle \le \|w_*\|\|U\| \le R\|U\|$. $\square$

### 4.2 An $L$-independent feasible separator of norm $R^2<23/10$

Expanding $\kappa'(u)=\frac{1}{2}+\frac{\arcsin u}{\pi}+\frac{u}{2\pi\sqrt{1-u^2}}$ gives $\kappa(u)=\frac{1}{2\pi}+\frac{1}{2}u+\frac{3}{4\pi}u^2+\sum_{k=2}^\infty\kappa_{2k}u^{2k}$ ($\kappa_{2k}>0$), lifting to an isometric Hilbert direct sum $\mathcal{D}$ with $\Psi_j(x)=\sqrt{\kappa_j}\|x\|^{1-j}x^{\otimes j}$ so $\|g_v\|_{\mathcal{H}_K}\le\|v\|_{\mathcal{D}}$ [Bietti & Mairal, 2019]. Let $T(x,x')$ be the degree-$\ge 4$ tail kernel, $A=(1,0,1)$, $E=(1,1,0)$,
$$\delta := T(A,A)-T(E,A)=\frac{5}{6}-\frac{4\sqrt{3}+9}{8\pi} > \frac{19}{100}, \qquad H(x) := \frac{T(A,x)-T(E,x)}{\delta}.$$
Then $H(A)=1$, $\|H\|_{\mathcal{H}_T}^2=2/\delta$, and $H(1,p,c)$ has the exact sign of $c-p$ on $\mathcal{S}_L$ since $1+c,1+p>0$ and even powers $2k\ge 4$ preserve order on $[0,\infty)$.

**Proposition 1 (Universal separator and norm bound; Lean `separator_margin_and_norm`).** *On $x=(1,p,c)$,*
$$g(x)=\frac{3}{5}(c-p)+\frac{2}{5}(c-p)\frac{p+c+\frac{1}{2}}{\sqrt{2}\,\|x\|}+\frac{1}{10}H(x)$$
*satisfies $y(p,c)\,g(1,p,c)\ge 1$ on every $(p,c)\in\mathcal{S}_L$ for all $L\ge 1$, and*
$$\|w_*\|_{\mathcal{H}_K}^2 \le \|g\|_{\mathcal{H}_K}^2 \le \|v_g\|_{\mathcal{D}}^2 = \frac{36}{25}+\frac{6\pi}{25}+\frac{1}{50\delta} < \frac{23}{10}. \tag{3}$$

*Proof.* Every term has sign $c-p$. For $|c-p|\ge 2$, $\frac{3}{5}|c-p|\ge 6/5>1$. For $|c-p|=1$ and $p+c\ge 3$, $2\|x\|^2=(p+c)^2+3\le(p+c+1/2)^2$, so the first two terms give $\ge 1$. At the remaining state $A=(1,0,1)$, $\frac{3}{5}+\frac{3}{10}+\frac{1}{10}=1$. The three orthogonal degree blocks in $\mathcal{D}$ cost $36/25$, $(2/5)^2(3\pi/2)=6\pi/25$ (using $M=(dv^\top+vd^\top)/(2\sqrt{2})$ with $d=(0,-1,1)\perp v=(1/2,1,1)$, $\|M\|_F^2=9/8$), and $1/(50\delta)$; using $\pi<3.141593$ and $\delta>19/100$ gives $R^2\approx 2.294198<23/10$. $\square$

### 4.3 Three-state ray witness ($p\ge 2$) and four-state witness ($p=1$)

Pick training states $A=(1,0,1)$ ($y=+1$), $B=(1,1,2)$ ($y=+1$), $C=(1,2,1)$ ($y=-1$), and $F=(1,3,4)$ ($y=+1$), all in $\mathcal{S}_L$ for $L\ge 4$. Along $z_t=(t,1,0)$ ($0\le t\le 1/2$) and at $E=(1,1,0)$, set
$$D(t) := \|\Phi(A)+\Phi(B)-2\Phi(C)+2\Phi(z_t)\|_{\mathcal{H}_K}^2, \qquad J := \|2\Phi(A)+\Phi(B)-9\Phi(C)+2\Phi(F)+7\Phi(E)\|_{\mathcal{H}_K}^2.$$

**Proposition 2 (Strict ray convexity and exact Gram bounds; Lean `ray_second_deriv_positive`, `ntk_endpoint_certificates`).** *$D''(t)\ge 8-12/\pi>4.18>0$ on $[0,1/2]$, and $D(0)<6$, $D(1/2)<6$, $J<85$. Hence $D(t)<6$ for every $t\in[0,1/2]$.*

*Proof.* For $h_x(t)=K(x,z_t)=nr\kappa(u)$ ($n=\|x\|$, $r=\sqrt{1+t^2}$, $u=(t+p)/(nr)$, $v=(1-pt)/(nr)$, $s=u^2$),
$$h_x''(t)=\frac{n}{2\pi r^3\sqrt{1-s}}\left[1-2s+\frac{(3-2s)v^2}{1-s}\right].$$
On $[0,1/2]$, $s_A\le 1/10$ and $s_B\le 3/10$ give $h_A'',h_B''\ge 0$, while for $C$, $2/3\le s_C\le 5/6$ and $v_C^2=5/6-s_C$ give $v_C^2/(1-s_C)\le 1/2$ and $h_C''\le 3/(2\pi)$. Since $K(z_t,z_t)=1+t^2$, $D''(t)=8+4(h_A''+h_B''-2h_C'')\ge 8-12/\pi>0$, so $D(t)\le\max(D(0),D(1/2))$. Using the half-angle identity $\arccos(d/\sqrt{n_1 n_2})=2\arctan(\sqrt{n_1 n_2-d^2}/(\sqrt{n_1 n_2}+d))$ and alternating $\arctan$ Taylor brackets, `ntk_endpoint_certificates` proves $D(0)<6, D(1/2)<6, J<85$ in Lean, and [verify_intervals.py](verify_intervals.py) certifies Table 2. $\square$

#### Table 2: Exact rational-interval certificates (`MAIS_O90.lean` and `verify_intervals.py`)

| Quantity | Exact rational enclosure | Certified threshold | Status |
| :--- | :---: | :---: | :---: |
| Tail gap $\delta=T(A,A)-T(E,A)$ | $0.199570263666 \pm 10^{-12}$ | $> 19/100$ | Lean + Python |
| Separator squared norm $R^2$ | $2.294197567706 \pm 10^{-12}$ | $< 23/10$ | Lean + Python |
| Ray endpoint $D(0)$ | $5.993813241992 \pm 10^{-12}$ | $< 6$ | Lean + Python |
| Ray endpoint $D(1/2)$ | $5.779702680482 \pm 10^{-12}$ | $< 6$ | Lean + Python |
| Nearest-probe norm $J$ | $84.793806971850 \pm 10^{-12}$ | $< 85$ | Lean + Python |
| Convexity floor $8-12/\pi$ | $4.180281365795 \pm 10^{-12}$ | $> 4 > 0$ | Lean + Python |

### 4.4 Main positive-diversity kernel SVM theorem

**Theorem B (Positive-diversity NTK kernel SVM verdict; Lean `svm_unseen_negative`, `margin_optimizer_probe`).** *For every integer $L\ge 4$ and every diversity $\varepsilon\in(0,1]$, the exact two-layer ReLU NTK hard-margin SVM $f_*$ satisfies*
$$f_*(1,p,0) < -\frac{p}{8}\quad(\text{all real }p\ge 2), \qquad f_*(1,1,0) < 0.$$
*At $s^*=(\lceil L/2\rceil,0)$, $f_*(1,p^*,0)<-p^*/8\le -1/4<0$, and the deterministic sign policy collects the coin from every starting state. The same bounds hold on any training subset containing $\{A,B,C\}$ (for $p\ge 2$) and $\{A,B,C,F\}$ (for $p=1$).*

*Proof.* For $p\ge 2$, set $t=1/p\in(0,1/2]$ and apply Lemma 1 with $\Phi(z_t)=\Phi(1,p,0)/p$: $4+\frac{2}{p}f_*(1,p,0)\le R\sqrt{D(t)}<\sqrt{(23/10)\cdot 6}=\sqrt{69/5}<15/4$, giving $f_*(1,p,0)<-p/8$. For $p=1$, Lemma 1 with $A,B,C,F$ gives $14+7f_*(1,1,0)\le R\sqrt{J}<\sqrt{(23/10)\cdot 85}=\sqrt{391/2}<14$, giving $f_*(1,1,0)<0$. $\square$

## 5. Consequence for Positive-Diversity Fixed-Kernel Logistic Flow

**Theorem C (Positive-diversity fixed-kernel logistic gradient flow).** *For every $L\ge 4$, every $\varepsilon\in(0,1]$, and any finite initial values $f_0$ on $\mathcal{S}_L$ and the unseen states (including the Gaussian-process prior, with no RKHS-norm assumption), the fixed-kernel logistic gradient flow $f_t=f_0+\langle w(t),\Phi(\cdot)\rangle$ ($w(0)=0$, $\dot{w}=-\nabla\mathcal{L}_\varepsilon(w)$) satisfies $f_t(1,p,0)\to-\infty$ for all $1\le p\le L$, with*
$$\limsup_{t\to\infty}\frac{f_t(1,p,0)}{\log(1/\mathcal{L}_\varepsilon(t))} \le -\frac{p}{8}\quad(p\ge 2), \qquad \limsup_{t\to\infty}\frac{f_t(1,1,0)}{\log(1/\mathcal{L}_\varepsilon(t))} < 0.$$

*Proof.* Convexity gives $\frac{1}{2}\frac{d}{dt}\|w-\alpha w_*\|^2\le\mathcal{L}_\varepsilon(\alpha w_*)-\mathcal{L}_\varepsilon(w)$, forcing $\mathcal{L}_\varepsilon(t)\to 0$ and every margin $m_i(t)=y_i f_t(x_i)\to+\infty$ [Soudry et al., 2018; Ji & Telgarsky, 2019]. Putting $M(t)=\log(1/\mathcal{L}_\varepsilon(t))$, we have $m_i\ge M-O(1)$ and $R\|\dot{w}\|\ge\langle w_*,\dot{w}\rangle\ge\sum_i\frac{\omega_i}{1+e^{m_i}}=(1+o(1))\mathcal{L}_\varepsilon$. Since $\dot{M}=\|\dot{w}\|^2/\mathcal{L}_\varepsilon$, $\|\dot{w}\|/\dot{M}\le R+o(1)$, giving $\|w(t)\|\le(R+o(1))M(t)$. Pairing $\tilde{w}(t)=w(t)/M(t)$ against the witnesses of Proposition 2 yields the stated bounds. $\square$

## 6. Relation to Prior Work, Scope, and Limitations

- **Comparison with prior coin-line results.** [MAIS-A8](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A8/MAIS-A8.tex) posed Problem 7.3 ([MAIS-O90](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O90.md)). [Holmes, 2026](https://github.com/Math-for-AI-Safety/MAIS/issues/28) gave the finite-width zero-diversity $1-(15/16)^m$ lower bound and explicitly left the positive-diversity kernel SVM open; [Xu, 2026](https://github.com/Math-for-AI-Safety/MAIS/issues/72) studied finite decisions at zero diversity and a finite-freezing basin at positive diversity. Our work combines a Lean 4.33.0 (`--trust=0`) proof of the zero-diversity finite-width lemmas (Theorem A) with the first uniform resolution of the positive-diversity NTK kernel SVM across all $L\ge 4$, all $\varepsilon\in(0,1]$, and the entire unseen column $1\le p\le L$ (Theorem B), plus the RKHS-norm-free fixed-kernel logistic flow theorem (Theorem C).
- **Scope and limitations.** (1) Unrestricted finite-width positive-diversity training dynamics remain open because the empirical NTK can evolve under cross-entropy training [Yu, Tian, & Chen, 2025; Chizat & Bach, 2020; Ji & Telgarsky, 2020]. (2) Hard-margin optimization depends on population support $\mathcal{S}_L$ rather than weight magnitudes; finite samples may omit rare states and finite-time training exhibits a frequency-dependent crossover time. (3) State $F=(1,3,4)$ requires $L\ge 4$ (while $A,B,C\in\mathcal{S}_L$ already for $L\ge 2$, covering $p\ge 2$ for $L\ge 2$).

## References

- S. Arora, S. S. Du, W. Hu, Z. Li, R. Salakhutdinov, and R. Wang (2019). *On exact computation with an infinitely wide neural net.* NeurIPS 32. [arXiv:1904.11955](https://arxiv.org/abs/1904.11955)
- A. Bietti and J. Mairal (2019). *On the inductive bias of neural tangent kernels.* NeurIPS 32. [arXiv:1905.12173](https://arxiv.org/abs/1905.12173)
- L. Chizat and F. Bach (2020). *Implicit bias of gradient descent for wide two-layer neural networks trained with the logistic loss.* COLT 2020. [arXiv:2002.04486](https://arxiv.org/abs/2002.04486)
- L. Chizat, E. Oyallon, and F. Bach (2019). *On lazy training in differentiable programming.* NeurIPS 32. [arXiv:1812.07956](https://arxiv.org/abs/1812.07956)
- Y. Cho and L. Saul (2009). *Kernel methods for deep learning.* NeurIPS 22. [Proceedings](https://proceedings.neurips.cc/paper/2009/hash/5751ec3e9a4feab575962e78e006250d-Abstract.html)
- A. D'Amour et al. (2022). *Underspecification presents challenges for credibility in modern machine learning.* JMLR 23(226):1–61. [arXiv:2011.03395](https://arxiv.org/abs/2011.03395)
- P. de Haan, D. Jayaraman, and S. Levine (2019). *Causal confusion in imitation learning.* NeurIPS 32. [arXiv:1905.11979](https://arxiv.org/abs/1905.11979)
- D. Holmes (2026). *MAIS-O86 candidate complete solution: the limit is 1, not the Gaussian process posterior Q(L).* [MAIS Issue #28](https://github.com/Math-for-AI-Safety/MAIS/issues/28)
- A. Jacot, F. Gabriel, and C. Hongler (2018). *Neural tangent kernel: convergence and generalization in neural networks.* NeurIPS 31:8571–8580. [arXiv:1806.07572](https://arxiv.org/abs/1806.07572)
- Z. Ji and M. Telgarsky (2019). *Risk and parameter convergence of logistic regression.* [arXiv:1803.07300](https://arxiv.org/abs/1803.07300)
- Z. Ji and M. Telgarsky (2020). *Directional convergence and alignment in deep learning.* NeurIPS 33. [arXiv:2006.06657](https://arxiv.org/abs/2006.06657)
- F. Johansson (2017). *Arb: Efficient arbitrary-precision midpoint-radius interval arithmetic.* IEEE Trans. Computers 66(8):1281–1292. [doi:10.1109/TC.2017.2690633](https://doi.org/10.1109/TC.2017.2690633)
- L. Langosco, J. Koch, L. Sharkey, J. Pfau, L. Orseau, and D. Krueger (2022). *Goal misgeneralization in deep reinforcement learning.* ICML 2022. [arXiv:2105.14111](https://arxiv.org/abs/2105.14111)
- Math for AI Safety (2026). *Agenda A8: Goal misgeneralization on the coin line.* [MAIS-A8.tex](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A8/MAIS-A8.tex)
- Math for AI Safety (2026). *Open Problem MAIS-O90 (Problem 7.3).* [MAIS-O90.md](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O90.md)
- R. Shah et al. (2022). *Goal misgeneralization: Why correct specifications aren't enough for correct goals.* [arXiv:2210.01790](https://arxiv.org/abs/2210.01790)
- D. Soudry, E. Hoffer, M. S. Nacson, S. Gunasekar, and N. Srebro (2018). *The implicit bias of gradient descent on separable data.* JMLR 19(70):1–57. [arXiv:1710.10345](https://arxiv.org/abs/1710.10345)
- M. Xu (2026). *MAIS-O8 partial progress: finite decisions at zero diversity.* [MAIS Issue #72](https://github.com/Math-for-AI-Safety/MAIS/issues/72)
- Z. Yu, S. Tian, and G. Chen (2025). *Divergence of empirical neural tangent kernel in classification problems.* ICLR 2025. [arXiv:2504.11130](https://arxiv.org/abs/2504.11130)
