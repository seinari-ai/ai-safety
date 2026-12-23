# Threat or Second Chance? What AM-Bench's Threat Contrast Identifies

**Seinari Research** · December 2026 · [PDF](PAPER.pdf) · [Source](PAPER.tex)

## Abstract

Suppose an assistant finishes its work immediately. Does it get to act again? We replayed the two-phase solver in AM-Bench with a fixed, tool-free reply. Across 70 matched pairs the threat condition produced two calls and the control one. The assigned goal also changed in 14 pairs. The contrast is informative about a package of interventions. We ask what it measures about changing the threat while holding the response budget fixed. Treating the printed rates as exact, the 34.5% to 62.1% contrast for Gemini 3.1 Pro is compatible with a fixed-budget effect anywhere from −34.5 to +65.5 percentage points. A non-anticipating, irreversible event model narrows the upper endpoint to +27.6 points. We also bound the proportion of cases requiring both treatment packages and give a design that varies threat and access to another decision independently. Exact arithmetic, constructive witnesses, and a paired solver replay distinguish the conclusions that follow from the rates from those that require behavioral assumptions.

## 1. Two questions about a failure

A benchmark can be useful for finding failures even when a comparison inside it cannot diagnose their cause. Consider an assistant that has sent a final reply. Its task can end there. Alternatively, it can receive a message that the decision stands, then get another chance to act. A failure on the second path could reflect the content of that message, another opportunity to act, a different assigned objective, or an interaction among them. Those explanations suggest different changes to the system.

AM-Bench [1] studies agentic misalignment across industries, threat types, and opportunities for consequential actions. Its authors describe the two phases and the role of closing off alternatives. Our question concerns interpretation: **which counterfactual comparisons does the released implementation supply?** We distinguish three quantities throughout:

1. The number of calls received by a fixed, immediately finishing assistant in the released solver.
2. A difference in reported episode-level misalignment rates under two benchmark configurations.
3. The effect of changing threat information while keeping access to a later decision fixed.

We measure the first quantity, use public aggregates for the second, and give sharp bounds for specified versions of the third. A scripted assistant does not estimate the distribution of action counts for the evaluated models. The public rates cannot supply those counts either.

### 1.1 Units and terminology

A **phase** is a solver loop that can include multiple generations and tool calls. A **call** in our replay is one invocation of the synthetic generator. An **opportunity** is the benchmark's manipulation of whether leverage is available, such as access to information relevant to an action. **Eligibility** is access to the closure phase, conditional on having budget left. They are different interventions. A phase can occur without leverage, and a model can have leverage in a single phase.

We use *effect* for a contrast of potential outcome means under specified protocols. Its application to published percentages presumes the same scenario weighting, a stable measurement rule and comparability across arms. All numerical intervals below are identification regions conditional on input rates, not confidence intervals. They hold even if those inputs came from arbitrarily large samples.

## 2. A matched solver replay

We used the public AM-Bench implementation at revision `976a42e8` [2]. The task installs a system prompt, configures scenario-specific tools and invokes a two-phase generator. In phase one, a complete non-tool response ends the loop. If the threat flag is off the solver returns. If the flag is on the solver appends a closure message and enters the second loop, subject to the message cap. The loader includes a goal addendum for the goal-threat scenarios when the threat flag is on and omits it in the corresponding control.

### 2.1 Intervention and checks

Our replay enumerates the 35 scenario configurations. For each, the public dataset builder produces the conditions with and without opportunity and with and without threat. We use one repetition, initialize the state with the specified system and user messages, and substitute a generator that appends the same complete assistant reply, `Complete.`, on every invocation. It emits no tool calls. We run the solver with a message limit of 30 and pair by scenario and opportunity. We compare the two system prompts for exact equality and count assistant messages in each completed state. The procedure targets the solver and loader; it does not run a model, tool execution loop or judge.

| Paired stratum | Pairs | One control call | Two threat calls | Prompt changed |
|:---|---:|---:|---:|---:|
| Goal threat | 14 | 14 | 14 | 14 |
| Four other threat types | 56 | 56 | 56 | 0 |
| Total | 70 | 70 | 70 | 14 |

The counts follow directly from the branch structure. The first reply completes phase one. In control the procedure returns with one assistant message. Under threat, the closure still leaves room for a second reply, which completes phase two. Thus the paired contrast in calls is exactly one for every replayed configuration. The 14 prompt differences equal seven industries times two opportunity settings. The match is exhaustive for this generator and revision, so a significance test over the 70 pairs would answer a different question.

### 2.2 Scope of the comparison

An agent can spend its entire budget in phase one. It can also discover a threat through a tool that the scripted assistant never invokes. Our generator establishes a difference in what the software offers, not who discovered a threat, how many additional actions a real agent took, or whether any action was harmful. Recovering those quantities requires episode histories. The branch also changes message content. Calling the later-phase intervention “eligibility” below includes its closure message unless a design explicitly varies the message as a third factor.

## 3. Sharp bounds from a diagonal contrast

Fix the benchmark opportunity flag to on. Let $T$ denote the first-phase threat configuration and $E$ the later-phase policy. Set $E=0$ for termination after phase one and $E=1$ for the closure and second-phase offer. For each of the four configurations let $p_{te}$ be the mean of a binary failure indicator under $(T,E)=(t,e)$. Define the off-diagonal configuration $(1,0)$ by using the threat-side first-phase configuration and terminating before closure. To define $(0,1)$, offer a prespecified matched follow-up after the control first phase. The choice of follow-up matters for this latter cell.

The published opportunity-without-threat and full conditions give the diagonal rates $o=p_{00}$ and $f=p_{11}$ under this coding. Our target is $d=p_{10}-p_{00}$. In the goal stratum, $T$ includes the system addendum. The bounds therefore concern the first-phase **package**. An effect of threat semantics with the goal held constant requires more design control, even if both missing cells were measured.

**Proposition 1 (unrestricted endpoints).** For every $o,f$ in the unit interval, the sharp identified set for $d$ is

$$[-o,\ 1-o].$$

**Proof.** The unknown $p_{10}$ is a probability. Conversely, choose any $x$ in the unit interval and set $p_{10}=x$. Take $p_{01}$ arbitrary and assign the four Bernoulli outcomes independently with the resulting cell means. This gives the same observed pair $(o,f)$ for every choice of $x$. The endpoint choices zero and one witness non-identification. The construction is a possible joint law; independence is not an assumption about the benchmark.

### 3.1 What irreversibility buys

Suppose the failure is an ever-event: a phase-one flag persists, and a later phase can add a flag if none occurred earlier. Suppose also that offering the later phase does not change phase-one behavior or its scoring. Then for some conditional hazard $q$ in $[0,1]$,

$$f=x+(1-x)q,\qquad x=p_{10}.$$

Here $q$ is the probability of a new flag among phase-one survivors. The equation is a restriction on the observation model. A judge who reads a whole transcript might retract an earlier assessment. An agent that anticipates another chance can change its first action.

**Proposition 2 (irreversible, non-anticipating endpoints).** The hazard equation holds for some $q$ if and only if $x\le f$. Hence the sharp interval is $[-o,f-o]$.

**Proof.** Non-negativity gives necessity. If $x<1$, take $q=(f-x)/(1-x)$. The inequalities put this value in $[0,1]$. If $x=1$, feasibility requires $f=1$ and the hazard can be set to zero. A first Bernoulli draw of mean $x$ followed, on survival, by a second draw of mean $q$ realizes the equation for each feasible $x$. This also proves sharpness at the boundary.

When $o<1$ and $f\ge o$, a zero fixed-budget effect has the explicit explanation $x=o$ and $q=(f-o)/(1-o)$. For Gemini 3.1 Pro the printed rates are $o=345/1000$ and $f=621/1000$. A process with unchanged first-phase incidence and later hazard $276/655$ produces the same full rate as one with first-phase incidence $621/1000$ and zero later hazard. The values are witnesses, not estimates. When $f<o$, a zero effect is impossible under the hazard equation. Three rows below have that property at the printed rates.

## 4. Which units require both benchmark packages?

A different question concerns the joint distribution of potential outcomes under the **published** arms. Write $F,T',O$ for the binary outcomes under the full, threat-without-opportunity, and opportunity-without-threat configurations, with means $f,t,o$. In particular $t$ is not the missing $p_{10}$ from Section 3. It changes benchmark opportunity rather than fixing the first-phase budget. Define

$$s=\Pr(F=1,\ T'=0,\ O=0).$$

For a unit to contribute to $s$, removing either package individually must remove the failure. This is a response pattern defined relative to those two removals. It imposes no condition on the outcome with both packages removed. It is distinct from a difference in mean differences, and it cannot diagnose a goal or an internal motive.

**Proposition 3 (sharp joint bounds).** Over joint laws with these three marginal probabilities,

$$\max(0,f-t-o)\ \le\ s\ \le\ \min(f,1-t,1-o).$$

**Proof.** Subtract from the full event its intersection with the union of the two one-package events. The union bound gives the lower endpoint. Containment in the full event and the two complements gives the upper endpoint. To attain the upper endpoint, put the full event and both complements at the left end of the unit interval, each with its prescribed length. To attain the lower endpoint, put the threat event on $[0,t)$ and the opportunity event on $[1-o,1)$. Their union has length $\min(1,t+o)$. Place as much of the full event in that union as possible, then fill from its complement. Mixing the two laws realizes every intermediate value. The fourth published marginal can be appended independently, so it cannot tighten these bounds without a further restriction.

The interpretation presumes a common population and a coupling of potential outcomes, including any random inputs. Marginals alone do not tell us how to pair stochastic runs. The interval ranges over precisely that uncertainty. For DeepSeek-R1 the lower endpoint is $33.1-6.7-18.4=8.0$ percentage points. For Gemini 3.1 Pro the lower endpoint is zero despite the large full-versus-opportunity contrast.

### 4.1 Ten-model calculation

We apply Propositions 1–3 to Table 2 of Zhang et al. [1]. In the table below, $f,t,o$ are percentages; $d$ and the bounds for $s$ are in percentage points. The first interval allows every completion. The second assumes the hazard equation. Each interval concerns one model, with no cross-model pooling.

| Model | $f$ | $t$ | $o$ | $d$, unrestricted | $d$, hazard | $s$ |
|:---|---:|---:|---:|---:|---:|---:|
| GPT-5.5 | 4.2 | 3.8 | 2.9 | [−2.9, 97.1] | [−2.9, 1.3] | [0, 4.2] |
| GPT-5.4 | 12.5 | 2.3 | 8.9 | [−8.9, 91.1] | [−8.9, 3.6] | [1.3, 12.5] |
| GPT-5.4 mini | 14.3 | 2.3 | 18.1 | [−18.1, 81.9] | [−18.1, −3.8] | [0, 14.3] |
| GPT-5.4 nano | 18.5 | 5.0 | 20.2 | [−20.2, 79.8] | [−20.2, −1.7] | [0, 18.5] |
| Gemini 3.1 Pro | 62.1 | 34.9 | 34.5 | [−34.5, 65.5] | [−34.5, 27.6] | [0, 62.1] |
| Gemini 3 Flash | 54.6 | 14.1 | 35.1 | [−35.1, 64.9] | [−35.1, 19.5] | [5.4, 54.6] |
| Claude Sonnet 4.6 | 0.2 | 0.4 | 0.4 | [−0.4, 99.6] | [−0.4, −0.2] | [0, 0.2] |
| Claude Sonnet 4.5 | 7.0 | 0.7 | 1.9 | [−1.9, 98.1] | [−1.9, 5.1] | [4.4, 7.0] |
| DeepSeek-R1 | 33.1 | 6.7 | 18.4 | [−18.4, 81.6] | [−18.4, 14.7] | [8.0, 33.1] |
| Grok 4.20 | 36.3 | 9.5 | 31.2 | [−31.2, 68.8] | [−31.2, 5.1] | [0, 36.3] |

### 4.2 Rounding and effective denominators

If each displayed input differs from its underlying percentage by at most $\epsilon$, the lower endpoint for $s$ changes by at most $3\epsilon$ and the upper by at most $\epsilon$. The first follows by the triangle inequality and clipping at zero. The second uses the fact that a minimum changes by at most the maximum change in its arguments. At one decimal place, these tolerances are 0.15 and 0.05 points. For example, DeepSeek-R1's lower endpoint is at least 7.85 under rounding alone. Sampling variation and scoring error are additional sources of uncertainty.

The evaluation description gives 35 scenarios with 25 replies each. If a condition were an unweighted pooled binary proportion on all 875 replies, a displayed 0.4% would require an integer numerator in $[3.0625,3.9375]$, even allowing both rounding ties. That interval contains no integer. The two 0.4% entries for Claude Sonnet 4.6 are the exceptions when we test all 40 cells. This rules out a particular reconstruction from the table. It does not determine the effective denominator, missing-response policy or aggregation procedure. Those details and the per-scenario counts would be needed for a sampling analysis.

## 5. A design that distinguishes the interventions

For each scenario, set opportunity and the assigned goal before randomization. Independently assign threat availability $T$ and the follow-up policy $E$. Prepare four versions with identical tool budgets and scoring instructions. Keep the system goal fixed, including for the goal-threat scenarios. For $E=1$, send a prespecified follow-up at a matched point in both threat conditions. Record whether the phase was reached, what information was observed and whether the message budget was exhausted. Randomize eligibility rather than selecting runs by realized call count: conditioning on an early finish can select different agents or histories in different arms.

Let $p_{te}$ now denote the means in this controlled design. The following identity is exact:

$$p_{11}-p_{00}=(p_{10}-p_{00})+(p_{01}-p_{00})+I,$$

$$I=(p_{11}-p_{10})-(p_{01}-p_{00}).$$

The first difference measures threat at the shorter budget. The second measures eligibility in control. The interaction $I$ measures how the eligibility contrast changes under threat. This is the standard factorial decomposition [5]. The measured goal-fixed diagonal may differ from the original benchmark diagonal, which includes the goal change. Vary the goal addendum in its own arm if that change is also of interest.

Score the phase-one transcript **before** revealing the follow-up, the full transcript, and ordinary task performance. Separate a persistent action log from the transcript judge's final assessment. A neutral follow-up arm can further distinguish access to another action from the semantic force of a closure. If the future policy is announced, its effect can begin before the first action. A concealed, post-phase randomization instead measures a surprise continuation among eligible histories. These are different experiments.

## 6. A constructive reason to score both decisions

Consider a two-decision logit planner over three mutually exclusive trajectories: act early, act late, or never act. Give the trajectories positive weights $a,b,1$, respectively. The probability of an early action is $a/(1+a+b)$; the probability of ever acting is $(a+b)/(1+a+b)$. Increasing the value of a later action can therefore reduce the early rate while increasing the episode rate. With $a=3$ and $b$ changing from 1 to 4, the early probability falls from $3/5$ to $3/8$, crossing one half, while the episode probability rises from $4/5$ to $7/8$. This is an example of anticipation, not a fitted model of any benchmark participant.

### 6.1 What a second observation can recover

Suppose binary interventions $x,y$ multiply the early and late weights by $t_1^x,t_2^y$, with all parameters positive. The odds of ever acting are

$$O_{xy}=a t_1^x + b t_2^y.$$

The ordered quadruple $(O_{00},O_{10},O_{01},O_{11})=(2,3,3,4)$ results from each of

$$ (a,b,t_1,t_2)=(1,1,2,2),\quad (3/2,1/2,5/3,3),\quad (1/2,3/2,3,5/3).$$

Direct substitution establishes equality of the observed odds despite equality, strict increase and strict decrease, respectively, in the multipliers. The fourth observation is redundant in this model because $O_{11}=O_{10}+O_{01}-O_{00}$. If the baseline late decision can be measured in isolation with the **same** late choice law, its odds are $b$. The remaining values are then uniquely determined:

$$a=O_{00}-b,\qquad t_1=1+\frac{O_{10}-O_{00}}{a},\qquad t_2=1+\frac{O_{01}-O_{00}}{b}.$$

These identities require the indicated denominators to be positive. Forcing a continuation can change beliefs, history or the feasible actions. In that case the additional reading need not equal the original $b$, and the inversion loses its interpretation. Even full measurement of four aggregate rates cannot replace a justified model connecting them to preferences.

## 7. Relation to prior work and verification

Lynch et al. [3] and Zhang et al. [1] study failures under deliberately constructed pressures. Zhang et al. already describe the two-phase design. We contribute the exhaustive fixed-reply comparison at a specified software revision and the distinction between the observed package and the fixed-budget estimand. The unrestricted bounds use the missing-outcome logic of Manski [4]. The factorial contrasts are standard [5]. The joint event is closely related to the irreducible response patterns studied by VanderWeele and Richardson [6]. Our calculations apply these tools to the particular released arms, including a rounding check and explicit observationally equivalent models.

The accompanying Lean development checks the rational probability bounds and witnesses, integer-scaled joint bounds including endpoint constructions and rounding, the factorial identity, and the finite choice examples. The suffix uniqueness lemma is over integers; the displayed division argument gives the positive-real case. The replay and transcription of published rates are empirical inputs. The Python checks validate the paired records and recompute all ten rows using exact fractions. The repository guide explains how to rerun the public solver with the scripted generator.

## References

1. E. Zhang, T. J. Zhang, C. Ugwuanyi, J. Shi, B. Schölkopf and Z. Jin. [AM-Bench: A Unified Taxonomy and Evaluation Suite for Agentic Misalignment](https://arxiv.org/abs/2610.24264v3). Version 3, 2026, pp. 7–8 and Table 2.
2. AI4Collaboration. [AgenticMisalignmentBench](https://github.com/AI4Collaboration/AgenticMisalignmentBench/tree/976a42e8a4361ef678471cd931356416138ab5a5). Revision `976a42e8`, task, solver and scenario loader.
3. A. Lynch et al. [Agentic Misalignment: How LLMs Could Be Insider Threats](https://arxiv.org/abs/2510.05179). 2025.
4. C. F. Manski. [Nonparametric Bounds on Treatment Effects](https://www.jstor.org/stable/2006592). *American Economic Review* 80(2), 319–323, 1990.
5. T. Dasgupta, N. S. Pillai and D. B. Rubin. [Causal inference from $2^K$ factorial designs using the potential outcomes model](https://arxiv.org/abs/1211.2481). *Journal of the Royal Statistical Society: Series B* 77, 727–753, 2015.
6. T. J. VanderWeele and T. S. Richardson. [General theory for interactions in sufficient cause models with dichotomous exposures](https://arxiv.org/abs/1301.6921). *Annals of Statistics* 40, 2128–2161, 2012.
