# Elementary Full-Space Fixed-$q$ Chowla Cancellation over $\mathbb{F}_{2^r}[T]$

[![Part I · Main Elementary Engine (This Repo)](https://img.shields.io/badge/Part_I_%C2%B7_Main_Elementary_Engine-This_Repo-1f6feb?style=for-the-badge&logo=github)](https://github.com/CappuChira/fq-char2-full-chowla-collapse)
[![Part II · Companion: Monodromy & 2-adic Spectrum](https://img.shields.io/badge/Part_II_%C2%B7_Monodromy_%26_2--adic_Spectrum-Companion_Repo-8957e5?style=for-the-badge&logo=github)](https://github.com/CappuChira/fq-char2-chowla-monodromy)
[![Part III · Companion: Exponential, Sub-Exp & Type II](https://img.shields.io/badge/Part_III_%C2%B7_Exponential_%26_Type_II-Companion_Repo-d29922?style=for-the-badge&logo=github)](https://github.com/429349613/fq-char2-superpoly-chowla)
[![Char-3 Sibling (F3 / F9) · fq-char3-chowla-legendre](https://img.shields.io/badge/Char--3_Sibling_(F3_%2F_F9)-fq--char3--chowla--legendre-2da44e?style=for-the-badge&logo=github)](https://github.com/CappuChira/fq-char3-chowla-legendre)

> [!IMPORTANT]
> **Three-Repository Characteristic-2 Chowla Program (Part I ↔ Part II & Part III)**
>
> | Repository | Role & Method | Unique Contributions | Lean 4.36 Scope |
> | :--- | :--- | :--- | :--- |
> | **Part I — [`fq-char2-full-chowla-collapse`](https://github.com/CappuChira/fq-char2-full-chowla-collapse) *(this repo)*** | Purely elementary Frobenius splitting + 3-step norm annihilation + $T$-duality (zero $\ell$-adic geometry) | Fibrewise $L^1$ bounds for fixed shifts: all-order arbitrary-shift $\mu$-Chowla over every $\mathbb{F}_{2^r}[T]$ (`Parts 1–28c`: $O_{q,\mathbf{h}}(n^{-1})$; extended via `Part29a–30c` to $O_{q,\mathbf{h}}((\log n)^2/n^2)$, prime-fibre $L^1$, uniform moving-shift Walsh/BDH & Gowers $U^s$ doubling), complete general-$L$ $\lambda$-Chowla, and four applications (short intervals, bounded-ANF Sarnak, progressions/BDH, and Gowers norms) | **135 `Part*.lean` modules, 1,487 `#print axioms` declarations** in `AxiomsCheck.lean` |
> | **Part II — [`fq-char2-chowla-monodromy`](https://github.com/CappuChira/fq-char2-chowla-monodromy) *(companion repo)*** | Independent geometric monodromy & fine local $2$-adic spectral companion (branched from `v1.1.1`) | Independent theories **not in Part I**: universal compact-group Cartan coset fourth-moment gap $\tau_4(K,f) \ge 2$, exact higher-order $2$-adic Walsh calculus ($\bmod 2^{m+k+1}$), closed-form base-$4$ carry automata, Deligne/Laumon + order-$3$ complex reflection monodromy, $2s=4,6,8$ spectral invariants ($J_4, J_6$), and $\theta \in [2/3, 1)$ reversal-duality AP probes | **10 modules, 218 Lean 4.36 theorems** + 30+ Python probes |
> | **Part III — [`fq-char2-superpoly-chowla`](https://github.com/429349613/fq-char2-superpoly-chowla) *(downstream companion, [Zenodo](https://doi.org/10.5281/zenodo.25012626))*** | Downstream Lake extension built on Part I (`Char2Chowla`, pinned `14025b63`): $d$-axis decoupling, pairwise-witness variance, marked prime-bin schedules, and Frobenius-freezing bilinear Type II | Super-polynomial $\exp(-c(\ln n)(\ln\ln n))$, sub-exponential $\exp(-c\sqrt{n})$, and exponential $q^{-\delta_k n}$ moving-shift $\mu$/$\lambda$-Chowla & Walsh estimates over every $\mathbb{F}_{2^r}[T]$; quarter-band $B \le (1/4-\varepsilon)n$ complex-weight Type II and signed Möbius and Liouville averages over products of two irreducibles; shift-averaged balanced Type II; mod-$8$ binary shift-$1$ correlation congruence & $2$-adic density $3/\pi^2$; Frobenius rank--nullity & $K[T]/(P^2)$ obstructions | **301 modules, 314 `#print axioms` headline theorems** (`v0.4.0`) + 43 Python suites |
>
> ```mermaid
> flowchart LR
>     F["Frobenius Splitting: F = F0^2 + T F1^2 (Char 2 Foundation)"]
>     P1["Part I: fq-char2-full-chowla-collapse (Elementary Global Engine, 135 Lean Modules)"]
>     P2["Part II: fq-char2-chowla-monodromy (Monodromy & 2-Adic Local Spectrum, 218 Theorems)"]
>     F -->|"3-Step Annihilation + T-Duality (All Shifts, Exp 1 -> Exp 2)"| P1
>     F -->|"Cartan tau4 >= 2 + Base-4 Automaton + Order-3 Reflections"| P2
>     P3["Part III: fq-char2-superpoly-chowla (Exponential, Sub-Exp & Type II, 301 Lean Modules)"]
>     P1 <-->|"Pinned v1.1.1 Base & Independent Geometric Cross-Checks"| P2
>     P1 -->|"Lake Dependency (14025b63): d-Axis, q^(-delta n) & Quarter-Band Type II"| P3
> ```
>
> *Sibling odd-characteristic project:* [`fq-char3-chowla-legendre`](https://github.com/CappuChira/fq-char3-chowla-legendre) proves unconditional Legendre–Möbius cancellation over $\mathbb{F}_3[T]$ and $\mathbb{F}_9[T]$ (`597` Lean 4.36 theorems).

[English PDF](paper/main.pdf) · [English LaTeX](paper/main.tex) · [中文 PDF](paper/main_zh.pdf) · [中文 LaTeX](paper/main_zh.tex) · [Part 29–30 notes](docs/PART29_30_EXP2_NOTES.md) · [Internal audit notes (2026-12-08)](XIAOGUO_REVIEW.md)

Lean 4.36 unconditionally checks **1,438 headline theorems across 128 modules (`Parts 1–28c`)** — further extended by PRs `#1` and `#3` (`Part29a–Part30c`, [notes](docs/PART29_30_EXP2_NOTES.md)) to **135 `Part*.lean` modules and 1,487 `#print axioms` declarations** (adding the $T$-dual $O_{q,\mathbf{h}}((\log n)^2/n^2)$ exponent-2 breakthrough, prime-fibre $L^1$ averages, uniform moving-shift Walsh/BDH, and all-order Gowers $U^s$ doubling) — with zero `sorry`, zero `admit`, and only the three standard axioms `[propext, Classical.choice, Quot.sound]`. Highlights include:

- **Complete arbitrary-order, arbitrary-shift $\mu$ Chowla over every $\mathbb{F}_{2^r}[T]$ (`Part24*`, `Part27*`, `Part29a–30a`)**: fibrewise $L^1$ and full-space bound $O_{q,\mathbf{h}}((\log n)^2/n^2)$ (Theorem 1.1(i); strengthening the $O_{q,\mathbf{h}}(1/n)$ baseline) for every $r \ge 1$ (down to $q = 2$), every $n \ge 2$, every order $L \ge 1$, and every fixed tuple of pairwise distinct shifts (including arbitrary mixed shifts), together with prime-fibre $L^1$ cancellation $O_{q,\mathbf{h}}((\log m)/m)$ (Theorem 1.1(ii)) and uniform quadratic-ANF / Walsh $L^\infty$ / Gowers $U^2$ bounds (Theorem 1.1(iii)), using pure characteristic-$2$ Berlekamp--Dalén trace phases with zero $\ell$-adic cohomology, zero Weil--Deligne bounds, and zero Chebotarev input.
- **Four quantitative applications for $\mu$ over $\mathbb{F}_2[T]$ (`Part25a1–25d3`, 27 modules, 202 checks; Theorem 1.3)**: odd-degree isotropic and anisotropic short-interval bounds, bounded-ANF Boolean phase / Sarnak disjointness, pointwise arithmetic progressions and level-$1$ Barban--Davenport--Halberstam (BDH) variance $O_{\mathbf{h}}(2^{R-n} + 1/n)$, and all-order Gowers $U^s$ uniformity with a polynomial-coefficient generalized von Neumann inequality.
- **Complete general-$L$ Liouville $\lambda$ Chowla over $\mathbb{F}_2[T]$ (`Part28a1–28c`, 5 modules, 29 checks; Theorem 1.2(i))**: *Quadratic-Dilation Gauge Invariance* + Global Dilated-Shift AP Möbius Chowla yield the unconditional explicit exponent-$1$ bound $O_{\mathbf{h}}(1/n)$ for $\prod_{i=1}^L \lambda(F + h_i)$ for every $L \ge 1$, every pairwise distinct shift tuple $\mathbf{h}$, and every $n \ge 1$.
- **One-point Liouville $\lambda$ applications and Frobenius-box square density (`Part26a–26p`, 16 modules, 77 checks; Theorem 1.2(ii))**: bounded-ANF Sarnak $O(2^{d_{\mathrm{ANF}}}/(n+1))$, pointwise additive-class/AP decay $O(1/(n+1))$ (full-space normalized), level-$1$ BDH variance $O(2^{R-n} + \sqrt{R+1}/(n+1))$, all-order Gowers $U^s$ uniformity + polynomial generalized von Neumann, and exact Frobenius-box square-divisor density $2^{-2\deg d}$.
- **Four pure-stdlib Python verification suites**: `run_all_fast.py` (13/13 smoke suites), `verify_part9_liouville_lambda.py`, `verify_part10_general_f2r.py`, and `verify_part11_global_liouville.py` — all passing with `0` mismatches across $\mathbb{F}_2, \mathbb{F}_4, \mathbb{F}_8$.

**2026 frontier context.**
- **Integer ordinary-average Chowla (`openai/math` Family 007, Oct 2026):** The [OpenAI Family 007 preprint and 1,539-module Lean 4 formalization](https://github.com/openai/math/blob/main/lean/docs/007.md) establish unconditional two-point ($k = 2$) ordinary-average Liouville/Chowla cancellation over $\mathbb{Z}$ along fixed nonproportional affine forms at rate $O(X/(\log X)^c)$ for an unspecified absolute constant $c > 0$. The integer ordinary-average problem at higher orders $k \ge 3$ remains open. Here, over every characteristic-$2$ polynomial ring $\mathbb{F}_{2^r}[T]$, we obtain explicit polynomial rates — $O_{q,\mathbf{h}}((\log n)^2/n^2)$ for $\mu$ (Theorem 1.1) and $O_{\mathbf{h}}(n^{-1})$ for $\lambda$ over $\mathbb{F}_2[T]$ (Theorem 1.2(i)) — for **all orders $L \ge 1$** and arbitrary pairwise distinct shifts by a completely elementary argument.
- **Classical RH and Dirichlet GRH (`lsernau/grh-lean`, Nov 2026):** Levent Alpöge released a complete Lean 4 formalization of the classical Riemann Hypothesis and Dirichlet GRH, independently confirmed by the Lean FRO and Mathlib Initiative to compile under standard axioms (with human peer review ongoing). Accordingly, we do not treat RH/GRH as unproven conjectures or frame unconditionality against GRH as our main selling point; our distinct contributions are a **human-readable, completely elementary proof** (no $\ell$-adic cohomology or large-scale machine search), **minimal field $q = 2$**, **fibrewise $L^1$ bounds with explicit polynomial rates** ($O_{q,\mathbf{h}}((\log n)^2/n^2)$ for $\mu$ and $O_{\mathbf{h}}(n^{-1})$ for $\lambda$), **all orders $L \ge 1$**, and a self-contained 135-module Lean 4.36 library.

---

## Plain-Language Overview

Over a finite field $\mathbb{F}_q$ ($q = 2^r$, $r \ge 1$), the polynomial Möbius function $\mu(F)$ assigns $+1$ to a squarefree polynomial with an even number of monic irreducible factors, $-1$ to one with an odd number, and $0$ if $F$ has a repeated factor; the completely multiplicative Liouville function assigns $\lambda(F) = (-1)^{\Omega(F)}$ counting irreducible factors with multiplicity ($\lambda(0) = 0$). The **Chowla conjecture** predicts that the values $\mu(F + h_1), \dots, \mu(F + h_L)$ (and likewise $\lambda(F + h_1), \dots, \lambda(F + h_L)$) decorrelate as the degree $n = \deg F \to \infty$.

In odd characteristic, fixed-$q$ Chowla theorems are proved under large-field hypotheses (e.g. $q > p^2 k^2 e^2$ for $k$-point Chowla in Sawin--Shusterman 2022) via $\ell$-adic cohomology, while characteristic $2$ had previously been proved only in the opposite large-$q$ limit ($q \to \infty$ at fixed degree $n > 2$, Carmon 2015). Klurman--Mangerel--Teräväinen (2023) proved two-point **logarithmic** Chowla over arbitrary $\mathbb{F}_q[T]$. Here we turn characteristic $2$ into an algebraic engine via the unique Frobenius splitting $F(T) = F_0(T)^2 + T F_1(T)^2$:

1. **Frobenius-Split Local Phase & Three-Step Norm Annihilation (Sections 3–4)**: Splitting a second time ($F_0 = A^2 + T B^2$, $F_1 = C^2 + T D^2$) factors $\prod_j \mu(F + h_j)$ into an infinity-place phase $\Phi^\infty$ (constant on balanced Frobenius sub-boxes) and simple-prime local characters whose numerator is cubic. In characteristic $2$ ($3! = 6 \equiv 0$), three differencing steps in the Frobenius-norm kernel $\mathcal{Y}_{\mathrm{FN}}(P)$ annihilate the local cubic phase identically with zero Weil/Deligne input. Multi-fibre van der Corput + greedy bin packing + a two-linear-form polynomial Selberg sieve yield arbitrary-power saving on good fibres and the top-slice exponent-$1$ bound (Proposition 4.4(ii)).
2. **$T$-Duality & $2 \times 2$ Quadrant $L^2$ Assembly (Section 5, Theorem 1.1)**: Excluding bad prime bands, squarefull tails, and Rankin tails of density $\varrho_1, \varrho_0 = O_{q,\mathbf{h}}(\log m / m)$ and swapping $(F_0, F_1)$ via characteristic-$2$ $T$-duality upgrades the full-space and fibrewise $L^1$ bound for $\mu$ over every $\mathbb{F}_{2^r}[T]$ to $O_{q,\mathbf{h}}((\log n)^2/n^2)$, yielding prime-fibre $L^1$ cancellation $O_{q,\mathbf{h}}((\log m)/m)$ and uniform quadratic-ANF / Walsh $L^\infty$ / Gowers $U^2$ bounds (`Part29a–30a`).
3. **Derivative-Bounded Even-Order $2s$-Cosets & Rademacher Equidistribution (Section 6, Theorem 1.4 & Corollary 1.5)**: Along cosets $F_0 = R + F_1 Q$ of codimension $\kappa = m - d_1$, every even-order $2s$-point Möbius product $\prod_{j=1}^{2s} \mu(F_Q + h_j^2)$ collapses to an exact $\mathbb{F}_2$-quadratic function of $Q$, evaluated by Dickson's theorem to give exponential saving in $m$ (`Part23*`, formalized for $q=2$).
4. **Square-Dilation Invariance & General-$L$ Liouville $\lambda$ Chowla (Section 7, Theorem 1.2)**: Expanding $\lambda(F) = \sum_{d^2 \mid F} \mu(F/d^2)$ over CRT-compatible tuples $\mathbf{d}$ with $\operatorname{lcm}_i d_i = D_{\mathrm{lcm}}$ produces quadratic dilations $(D_{\mathrm{lcm}}/d_i)^2$ whose local distortion has ANF degree $\le 2$ and vanishes identically under the existing three-step differencing engine with zero extra Cauchy--Schwarz steps (`Part28*`). Combined with one-point pullback/truncation arguments (`Part26*`), this proves general-$L$ $\lambda$ Chowla and one-point $\lambda$ Sarnak, AP/BDH, and Gowers bounds over $\mathbb{F}_2[T]$.
5. **Four Quantitative Applications for $\mu$ over $\mathbb{F}_2[T]$ (Section 8, Theorem 1.3)**: Short intervals and anisotropic Frobenius boxes, bounded-ANF Boolean phases / Sarnak disjointness and additive polynomial phases, pointwise arithmetic progressions and level-$1$ BDH variance, and all-order Gowers $U^s$ uniformity + polynomial-coefficient generalized von Neumann (`Part25*`).

**Bilingual Manuscript Structure (`paper/main.tex`, `paper/main_zh.tex`).** Written by **Haoyu Wang**, **Changlong Du**, and **Xidan Song** (`31` pages EN / `26` pages ZH), the manuscript places all main results (`Theorems 1.1–1.4` and `Corollary 1.5`, including the exponent-$2$ $O_{q,\mathbf{h}}((\log n)^2/n^2)$ theorem) up front in Section 1, followed immediately in Section 2 by a dedicated **Notation and Conventions** table enforcing strict single-meaning symbol disambiguation: $\kappa$ for slice codimension, $S_{\mathrm{sqf}}$ for the squarefull part of $F_1$, $H_0, H_1$ for Frobenius-box widths, $d_{\mathrm{ANF}}$ for Boolean ANF degree, $M$ and $R = \deg M$ for AP/BDH moduli, $D_{\mathrm{lcm}} = \operatorname{lcm}_i d_i$ for square-divisor lcms, $j_0, j_{\mathrm{top}}$ for prime-band cutoffs, and $T$ for the polynomial indeterminate in prose (`X` reserved for Lean names).

---

## Main Proved Theorems

Let $q = 2^r$ ($r \ge 1$, **including $q = 2$**), let $\mathcal{M}_n(\mathbb{F}_q)$ denote monic degree-$n$ polynomials ($|\mathcal{M}_n(\mathbb{F}_q)| = q^n$), let $\mathcal{I}_m(\mathbb{F}_q) \subset \mathcal{M}_m(\mathbb{F}_q)$ denote monic irreducibles of degree $m$ ($I_q(m) = |\mathcal{I}_m(\mathbb{F}_q)|$), and let $\mathcal{F}_{m, d_1}(\mathbb{F}_q) := \{F = F_0^2 + T F_1^2 \in \mathcal{M}_{2m}(\mathbb{F}_q) : \deg F_1 \le d_1\}$ ($|\mathcal{F}_{m, d_1}| = q^{m+d_1+1}$).

| Result (Manuscript) | Family & Scope | Proved Quantitative Rate | Lean 4.36 Modules |
| :--- | :--- | :--- | :--- |
| **Theorem 1.1(i)** *(§§3–5)* | **Full-space & fibrewise $L^1$ $\mu$ Chowla over every $\mathbb{F}_{2^r}[T]$** — all $q = 2^r$ ($r \ge 1$), all $L \ge 1$, all pairwise distinct (including mixed) shifts $\mathbf{h}$, all $n \ge 2$ | $\dfrac{1}{q^n}\sum_{F_1}\left|\sum_{F_0}\prod_{j=1}^L \mu(F_0^2+TF_1^2+h_j)\right| \ll_{q,\mathbf{h}} \dfrac{(\log n)^2}{n^2}$ | **`Part27a1–27b2D`**, **`Part29a–29d`**, **`Part30a`** (every finite char-$2$ field $K$) |
| **Theorem 1.1(ii)** *(§§3–5)* | **Prime-fibre $L^1$ $\mu$ Chowla** over odd degrees $n = 2m+1$ ($m \ge 2$), averaged over monic irreducibles $P \in \mathcal{I}_m(\mathbb{F}_q)$ | $\dfrac{1}{I_q(m)}\sum_{P \in \mathcal{I}_m(\mathbb{F}_q)}\dfrac{1}{q^{m+1}}\left|\sum_{F_0 \in V_{m+1}} f_{\mathbf{h}}(F_0^2+TP^2)\right| \ll_{q,\mathbf{h}} \dfrac{\log m}{m}$ | **`Part29d`**, **`Part30a`** |
| **Theorem 1.1(iii)** *(§§3–5)* | **Uniform quadratic-ANF Sarnak, global Walsh $L^\infty$, and Gowers $U^2$** over every $\mathbb{F}_{2^r}[T]$ ($\dANF(\Phi) \le 2$, all $n \ge 2$) | Fibrewise $L^1$ & Walsh $L^\infty$: $\ll_{q,\mathbf{h}} (\log n)^2/n^2$; Gowers $\|f_{\mathbf{h},n}\|_{U^2(V_n)} \ll_{q,\mathbf{h}} (\log n)/n$ | **`Part29d`**, **`Part30a`** |
| **Proposition 4.4(ii)** *(§4)* | **Top-slice exponent-$1$ fibrewise $L^1$ $\mu$ Chowla** on $\mathcal{S}_{m, m-\kappa}(\mathbb{F}_q)$ for $1 \le \kappa \le m/(20L)$ | $\ll_{q,\mathbf{h}} \kappa/m$ | **`Part27a1–27b2D`** (also `Part17a–24b2` for $\mathbb{F}_2$) |
| **Theorem 1.2(i)** *(§7)* | **Complete general-$L$ Liouville $\lambda$ Chowla over $\mathbb{F}_2[T]$** — all $L \ge 1$, all pairwise distinct $\mathbf{h} \in \mathbb{F}_2[T]^L$, all $n \ge 1$ | $\dfrac{1}{2^n}\sum_{F_1}\left|\sum_{F_0}\prod_{j=1}^L \lambda(F_0^2+TF_1^2+h_j)\right| \ll_{\mathbf{h}} \dfrac{1}{n}$ | **`Part28a1–28c`** (5 modules, 29 checks) |
| **Theorem 1.2(ii)** *(§7)* | **One-point Liouville $\lambda$ Sarnak, pointwise APs, level-$1$ BDH, all-order Gowers $U^s$, and Frobenius-box $d^2$-density** over $\mathbb{F}_2[T]$ | Bounded-ANF $O(2^{d_{\mathrm{ANF}}}/(n+1))$; Walsh $L^\infty$ & full-space-normalized APs $O(1/(n+1))$; BDH $O(2^{R-n}+\sqrt{R+1}/(n+1))$; $U^2 \ll (n+1)^{-1/2}$, $U^3, U^s \to 0$; exact $d^2$-density $2^{-2\deg d}$ | **`Part26a–26p`** (16 modules, 77 checks) |
| **Theorem 1.3(A)–(D)** *(§8)* | **Four quantitative applications for $\mu$ over $\mathbb{F}_2[T]$**: (A) odd-degree isotropic ($0 \le \Delta \le n/6$) & anisotropic ($H_1 \ge (\frac{1}{2}+\delta)m$) short intervals; (B) bounded-ANF Sarnak & additive polynomial phases; (C) pointwise APs ($3\deg J, 3\deg S \le \lfloor n/2 \rfloor$) & level-$1$ BDH; (D) all-order Gowers $U^s$ & complexity-$\le s$ polynomial-coefficient generalized von Neumann | (A) $O_{\mathbf{h}}((\Delta+1)/n)$ & $O_{\mathbf{h},\delta}(1/n)$; (B) $O_{\mathbf{h}}(2^{d_{\mathrm{ANF}}}/n)$ & $O_{\mathbf{h}}((b+1)/n)$; (C) $O_{\mathbf{h}}((\deg J+1)/n)$ & $O_{\mathbf{h}}(2^{R-n}+1/n)$; (D) $O_{\mathbf{h},s}(n^{-1/2^{s-1}})$ & $O_{\Psi,s}(n^{-1/2^s})$ | **`Part25a1–25d3`** (27 modules, 202 checks) |
| **Theorem 1.4(i)–(iii)** *(§6)* | **Exponential saving on derivative-bounded even-order $2s$-cosets** $\mathcal{F}_{m, \lfloor \theta m \rfloor}(\mathbb{F}_q)$ ($\theta \in (\frac{1}{2}, 1)$), single slices $\mathcal{S}_{m, m-\kappa}(\mathbb{F}_q)$ ($1 \le \kappa \le (m - H_{\max})/2$), and odd-shift dual $\mathcal{F}_{m, d}^{\mathrm{odd}}(\mathbb{F}_q)$ | $O_{q,\mathbf{h},s,\theta}(m^{C_s} q^{-\delta(\theta) m})$; slice $O_{q,\mathbf{h},s}(m^2 q^{-(m/2-\kappa)} + m^{\sqrt{6s}-1} q^{-\kappa/2})$ ($O(m^{C_s} q^{-\kappa/2})$ for $\kappa \le m/3$) | **`Part23a1–23b3`** (formalized for $q = 2$) |
| **Corollary 1.5** *(§6)* | **Admissible density, all even Rademacher moments, and $2^{-(L-1)}$ antipodal sign-pattern equidistribution** on $\mathcal{F}_{m,\lfloor\theta m\rfloor}^{\mathrm{adm}}(\mathbb{F}_q)$ (all $L \ge 1$, density $c_q(\mathbf{h}) + O_{q,L}((d+1)^L q^{-d})$) | Exponentially small error $O_{q,\mathbf{h},\theta}(m^{C_{\lfloor L/2 \rfloor}} q^{-\delta(\theta) m})$ | **`Part23c1–23c2`** (formalized for $q = 2$) |

---

## Honest Scope Boundaries & Open Gaps

1. **Remaining Liouville $\lambda$ gaps (Section 9.1):**
   - *Arbitrary-center Frobenius-box short intervals / anisotropic boxes for $\lambda$*: `Part26p` proves exact density $2^{-2\deg d}$ for $d^2 \mid (u^2 + Tv^2)$ in $0$-centered boxes, whereas for an arbitrary center $F_*$ the quotient set $\{G : d^2 G \in F_* + \mathrm{Box}\}$ is empty or an affine Frobenius box, requiring uniform quotient-box estimates and a square-divisor tail bound.
   - *Shifted ($L \ge 2$) analogues of Theorem 1.2(ii)*: `Part28*` proves full-space general-$L$ $\lambda$ Chowla, while `Part26*` certifies the one-point Sarnak, AP/BDH, and Gowers bounds only for $L = 1$ (and combining `thm_liouville_poly_generalized_von_neumann` with `liouville_gowers_all_orders` into a standalone quantitative configuration corollary is not separately packaged in Lean).
   - *General $\mathbb{F}_{2^r}[T]$ ($r \ge 2$) Liouville $\lambda$ formalization*: `Part27*` and `Part29*`–`30a` cover every finite char-$2$ field for $\mu$, whereas `Part28*` currently targets $\mathbb{F}_2[T]$ (with $\mathbb{F}_4[T]$ cross-checked computationally in `verify_part9_liouville_lambda.py`).
   - *Sharpening the $\lambda$ BDH error to $O(2^{R-n} + 1/n)$*: `Part26o` controls the divisor weight $\tau_R(U)$ via Cauchy--Schwarz against $\|\lambda_n\|_{U^2}^4$, giving $O(2^{R-n} + \sqrt{R+1}/(n+1))$ rather than the $O(2^{R-n} + 1/n)$ proved for $\mu$ in `Part25c3`.
2. **Characteristic-$2$ twin primes and binary Goldbach (Section 9.1):** Over $\mathbb{F}_2[T]$, every irreducible $P$ of degree $\ge 2$ satisfies $T(T+1) \mid (P+1)$, making $T^2+T$ the minimal admissible prime shift; establishing an asymptotic formula for twin-prime pairs $(P, P+T^2+T)$ or counting representations of $N$ as a sum of two irreducibles lies beyond these unshifted correlation methods.
3. **Formalization scope notes (Section 9.2):** All main theorems in the manuscript (Theorems 1.1–1.4 and Corollary 1.5) are completely elementary with zero $\ell$-adic cohomology, Weil--Deligne, or Chebotarev input. Theorem 1.4 and Corollary 1.5 are currently formalized in Lean for $q = 2$ only (the $q = 2^r$, $r \ge 2$ proof is in Section 6 of the manuscript), while `Part30b`–`30c` contain additional Lean-verified moving-shift exponent-$2$ Walsh/BDH/Gowers upgrades not stated in the main text.

**Companion Monodromy & $2$-Adic Local Spectral Repository (Part II):** The independent geometric monodromy route (Deligne/Laumon Fourier transform, order-$3$ complex reflection groups, universal Cartan coset fourth-moment gap $\tau_4(K,f) \ge 2$, exact higher-order $2$-adic Walsh calculus $\bmod 2^{m+k+1}$, closed-form base-$4$ carry automata, $2s=4,6,8$ spectral invariants $J_4, J_6$, and $\theta \in [2/3,1)$ reversal-duality AP probes) is maintained in [**Part II: `fq-char2-chowla-monodromy`**](https://github.com/CappuChira/fq-char2-chowla-monodromy) (`218` Lean 4.36 theorems + `30+` pure-Python probes).

**Downstream Exponential, Sub-Exponential & Bilinear Type II Repository (Part III):** The downstream Lake extension built directly on `Char2Chowla` (super-polynomial $\exp(-c(\ln n)(\ln\ln n))$, sub-exponential $\exp(-c\sqrt{n})$, and exponential $q^{-\delta_k n}$ moving-shift $\mu$/$\lambda$ correlations and Walsh bounds across every $\mathbb{F}_{2^r}[T]$; quarter-band $B \le (1/4-\varepsilon)n$ complex-weight Type II and signed Möbius and Liouville averages over products of two irreducibles; shift-averaged balanced Type II; mod-$8$ binary correlation congruences; and Frobenius rank--nullity / $K[T]/(P^2)$ obstructions) is maintained in [**Part III: `fq-char2-superpoly-chowla`**](https://github.com/429349613/fq-char2-superpoly-chowla) ([Zenodo Concept DOI `10.5281/zenodo.25012626`](https://doi.org/10.5281/zenodo.25012626), `301` Lean 4.36 modules, `314` audited headline declarations in `v0.4.0`, + `43` Python verification suites).

---

## Empirical Verification Census (4 Pure-Stdlib Python Suites)

All scripts in `python/` use pure-stdlib Python 3.10+ (`python -B -I`), cross-checking Berlekamp factorization parity against distinct-degree factorization with **zero mismatches**:

```bash
# 1. Core 13-suite fast smoke runner (EXIT=0)
python -B -I python/run_all_fast.py

# 2. Part 9: Liouville lambda square divisors, Frobenius-box density, BDH, Gowers U^2/U^3 (F_2 & F_4)
python -B -I python/verify_part9_liouville_lambda.py

# 3. Part 10: General F_{2^r}[T] (F_2, F_4, F_8) Berlekamp-Dalen phases, 3-step annihilation, Chowla sweeps
python -B -I python/verify_part10_general_f2r.py

# 4. Part 11: Global dilated-shift mu -> lambda CRT budget, Quadratic-Dilation Gauge Invariance & Chowla decay
python -B -I python/verify_part11_global_liouville.py
```

Three levels of evidence are strictly separated: **(i) Proved** analytical/algebraic theorems (and Lean-certified closures); **(ii) Exact rational/integer verification on stated finite populations** across `run_all_fast.py` (13 suites, including `verify_arbitrary_shift_chowla.py` with 282,181 checks, `verify_supercritical_and_doublefrob.py` with 36,020 checks, `verify_odd_order_and_mixed_slices.py` with 16,279 checks, `verify_odd_shifts_caseCD.py`, `verify_exponent_one_and_hypercubes.py`, `verify_exact_walsh_and_full_parseval.py`, and `verify_fruit1_r2_fixes.py`), `verify_part9_liouville_lambda.py`, `verify_part10_general_f2r.py`, and `verify_part11_global_liouville.py`; and **(iii) Floating-point DP / fitted exponents** (`wave82a`, `wave82b`), explicitly flagged as numerical diagnostics rather than proofs.

---

## Lean 4.36 Scope: 135 Modules, 1,487 Audited Headline Theorems

The `lean/Char2Chowla` project builds cleanly on `leanprover/lean4:v4.36.0` with `lake --wfail build` (zero errors, zero warnings) and passes `python -B -I lean/verify_axioms.py` across **135 `Part*.lean` modules (`Parts 1–30c`)** and **1,487 `#print axioms` checks** in `lean/Char2Chowla/AxiomsCheck.lean` (zero `sorry`, zero `admit`, zero `sorryAx`/`Lean.ofReduceBool`/`Lean.trustCompiler`; every declaration uses only a subset of `{propext, Classical.choice, Quot.sound}`):

| Check `#` | Modules | Count | Certified Mathematical Scope |
| ---: | :--- | ---: | :--- |
| `1–115` | `Part1QuadraticCollapse`–`Part8WittHenselMod8` | 8 mods, 115 checks | Frobenius-split squarefreeness, Dickson theorem, Double-Frobenius 2D Walsh $\le 4q_P$, $2s$-point polarization & Rademacher identities, half-space Parseval ($\frac{2}{3}$), Stickelberger--Dalén bridge, Witt--Hensel mod-8 lifts |
| `116–1091` | `Part9`–`Part24b2` | 60 mods, 976 checks | Unconditional mod-8 Stickelberger--Swan--Dalén (`Part13`), coset Chowla (`Part15*`), full-space Case A at $n^{-1/6+\varepsilon}$ / $n^{-1/3+\varepsilon}$ / $n^{-4/9+\varepsilon}$ (`Part17*`–`Part18*`), elementary exponent-$1$ binary Cases A--D (`Part19*`–`Part21b`), $2^d$-hypercubes (`Part22*`), Theorem 1.4(i)–(iii) & Corollary 1.5 (`Part23*`), and complete arbitrary-order, arbitrary-shift $\mu$ Chowla over $(\mathbb{Z}/2\mathbb{Z})[X]$ (`Part24a1–24b2`) |
| `1092–1293` | `Part25a1`–`Part25d3` | 27 mods, 202 checks | Four quantitative applications for $\mu$ over $\mathbb{F}_2[T]$ (Theorem 1.3): (A) short intervals & anisotropic boxes (`Part25a*`, 29), (B) bounded-ANF Sarnak & polynomial phases (`Part25b*`, 43), (C) pointwise APs & level-$1$ BDH $O(2^{R-n}+1/n)$ (`Part25c*`, 107), (D) all-order Gowers $U^s$ & polynomial generalized von Neumann (`Part25d*`, 23) |
| `1294–1332` | `Part27a1`–`Part27b2D` | 12 mods, 39 checks | **Complete arbitrary-shift $\mu$ Chowla over every finite char-$2$ field $K$** (`GaloisField 2 r`, all $r \ge 1$; Proposition 4.4(ii) & base engine for Theorem 1.1): pure char-$2$ Berlekamp--Dalén trace phases (zero mod-8 lifts), uniform-in-$q$ Rankin/Selberg/multi-fibre VdC, `thm_complete_char2_chowla_full_Fq` & `thm_complete_char2_chowla_corr_Fq` |
| `1333–1409` | `Part26a`–`Part26p` | 16 mods, 77 checks | **One-point Liouville $\lambda$ applications & Frobenius-box square density** over $\mathbb{F}_2[T]$ (Theorem 1.2(ii)): square-divisor identity, bounded-ANF Sarnak (`Part26e`), additive classes & APs (`Part26g`), level-$1$ BDH $O(2^{R-n}+\sqrt{R+1}/(n+1))$ (`Part26n–o`), all-order Gowers $U^s$ (`Part26j–m`) + polynomial generalized von Neumann (`Part26f`), and exact density $2^{-2\deg d}$ (`Part26i, p`) |
| `1410–1438` | `Part28a1`–`Part28c` | 5 mods, 29 checks | **Complete general $L \ge 1$ Liouville $\lambda$ Chowla over $\mathbb{F}_2[T]$** (Theorem 1.2(i)): CRT compatible-tuple degree budget & count (`Part28a1`), Quadratic-Dilation Gauge Invariance (`Part28b1–b2`), Global Dilated-Shift AP $\mu$ Chowla (`Part28b3`), and `thm_complete_char2_liouville_chowla_full` / `_corr` (`Part28c`) |
| `1439–1487` | `Part29a`–`Part30c` | 7 mods, 49 checks | **Exponent-$2$ $T$-Dual Quadrant Assembly & Moving-Shift Doubling** (Theorem 1.1): $O_{q,\mathbf{h}}((\log n)^2/n^2)$ full-space & fibrewise $L^1$ $\mu$-Chowla, prime-fibre $L^1$ $O((\log m)/m)$, uniform quadratic-ANF Sarnak, global Walsh $L^\infty$ & Gowers $U^2$ over every $\mathbb{F}_{2^r}[T]$ (`Part29a–30a`), plus uniform moving-shift exponent-$2$ Walsh/BDH/Gowers $U^s$ (`Part30b–30c`) |

---

## Repository Layout

```text
fq-char2-full-chowla-collapse/
├── README.md
├── XIAOGUO_REVIEW.md                            # Internal dual-axis audit notes (2026-12-08)
├── LICENSE
├── CITATION.cff
├── .gitattributes
├── .gitignore
├── docs/
│   └── PART29_30_EXP2_NOTES.md                  # Technical notes on Part29a–Part30c exponent-2 upgrade
├── paper/
│   ├── main.tex                                 # 30-page English manuscript (Theorems 1.1–1.4, Cor. 1.5)
│   ├── main.pdf                                 # Compiled English PDF (Tectonic / XeTeX + BibTeX, 0 warnings)
│   ├── main_zh.tex                              # 25-page Chinese manuscript (exact theorem/label mirror)
│   ├── main_zh.pdf                              # Compiled Chinese PDF (Tectonic + xeCJK + BibTeX, 0 warnings)
│   └── refs.bib                                 # Verified published & 2026 frontier references (17 entries)
├── lean/
│   ├── lean-toolchain                           # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                            # Lake project (Char2Chowla + AxiomsCheck)
│   ├── Char2Chowla.lean                         # Root library import (135 Part*.lean modules)
│   ├── verify_axioms.py                         # Release gate: compile + 1,487 #print axioms audit
│   └── Char2Chowla/
│       ├── Part1QuadraticCollapse.lean ... Part24b2CompleteChar2Chowla.lean   # 68 core modules (1,091 checks)
│       ├── Part25a1AffineFibreSlicing.lean ... Part25d3PolyGenVonNeumann.lean # 27 Theorem 1.3 mu-application modules (202 checks)
│       ├── Part26aLiouvilleSquareDivisors.lean ... Part26pFrobeniusBoxSquareDivisors.lean # 16 lambda modules (77 checks)
│       ├── Part27a1FrobSplitAndMobiusFq.lean ... Part27b2DCompleteChowlaFq.lean           # 12 general-Fq modules (39 checks)
│       ├── Part28a1LiouvilleDecomp.lean ... Part28cCompleteLiouvilleChowla.lean           # 5 general-L lambda modules (29 checks)
│       ├── Part29aTDualLocalAndVdCFq.lean ... Part30cExp2BDHAndGowersUs.lean               # 7 exp-2 & moving-shift modules (49 checks)
│       └── AxiomsCheck.lean                     # #print axioms audit on all 1,487 headline theorems
└── python/
    ├── run_all_fast.py                          # Fast verification runner (13 suites, EXIT=0)
    ├── verify_part9_liouville_lambda.py         # Part 9: Liouville lambda suite (F_2 & F_4)
    ├── verify_part10_general_f2r.py             # Part 10: General F_{2^r}[T] suite (F_2, F_4, F_8)
    ├── verify_part11_global_liouville.py        # Part 11: Global dilated-shift mu -> lambda suite
    └── ...                                      # Individual verifiers & numerical probes
```

---

## Standalone Reproduction Instructions

```bash
# 1. Pure-stdlib Python verification suites (Python 3.10+, isolated mode)
python -B -I python/run_all_fast.py
python -B -I python/verify_part9_liouville_lambda.py
python -B -I python/verify_part10_general_f2r.py
python -B -I python/verify_part11_global_liouville.py

# 2. Lean 4.36.0 full build (135 Part modules) and 1,487-theorem axioms audit
cd lean && lake --wfail build
python -B -I verify_axioms.py

# Or against an external built Mathlib Lake project:
python -B -I lean/verify_axioms.py --mathlib-project <path-to-built-lake-project>

# 3. Compile LaTeX manuscripts (English & Chinese)
cd paper && tectonic main.tex
# or: pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
tectonic main_zh.tex   # Chinese xeCJK build (requires SimSun/SimHei/KaiTi/FangSong fonts)
```

## Contact

- **Authors:**
  - **Haoyu Wang** (Northeast Agricultural University, NEAU, ORCID: [`0009-0004-8109-1764`](https://orcid.org/0009-0004-8109-1764)) — `mianyuanchaofanhenhaochi@neau.edu.cn`
  - **Changlong Du** (Independent Researcher, ORCID: [`0000-0002-2506-2270`](https://orcid.org/0000-0002-2506-2270)) — `duchanglong666@gmail.com`
  - **Xidan Song** *(Corresponding author)* (School of Computer Science, Wuhan University, ORCID: [`0000-0003-2612-6296`](https://orcid.org/0000-0003-2612-6296)) — `liuqingdamafen@whu.edu.cn`

## License

MIT License. See `LICENSE`.
