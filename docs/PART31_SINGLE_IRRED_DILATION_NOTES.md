# Part 31 Technical Notes: Elementary Dilation-Collapse Power Saving on Single Irreducible and $> 1/2$-Rough Composite Frobenius Fibres over $\mathbb{F}_{2^r}[X]$

## 1. Scope and Relationship to Upstream `Part27*` and `Part29*–30a`

For a finite field $K = \mathbb{F}_{2^r}$ ($q = |K| = 2^r$, $r \ge 1$) and an odd degree $n = 2m + 1$, every monic polynomial $F \in \mathcal{M}_{2m+1}(K)$ decomposes uniquely as $F = F_0^2 + X F_1^2$ with $F_1 \in \mathcal{M}_m(K)$ and $F_0 \in V_{m+1} := \mathrm{degreeLT}\,K\,(m+1)$. The single-fibre 1-point ($L = 1$) Möbius sum is
$$\mathrm{oddFibreSumK}(0, m, F_1) = \sum_{F_0 \in V_{m+1}} \mu_K(F_0^2 + X F_1^2).$$

Upstream `Part29d.cor_prime_fibre_char2_chowla_Fq` obtains $O_{L,h,q}((\log m)/m)$ **on average** over $P \in \mathcal{I}_m$ for every $L \ge 1$ via $T$-duality + $2 \times 2$ quadrant $L^2$. The new strictly additive module `Char2Chowla.Part31SingleIrredDilationFq` (importing only `Char2Chowla.Part27b2DCompleteChowlaFq`, with zero modifications to `Part1`–`Part30c`) proves **unconditional pointwise exponential power saving** at $L = 1$ on **every individual irreducible fibre** $P \in \mathcal{I}_m$ and on **every $> 1/2$-rough composite fibre** $F_1 = P \cdot R$ ($\deg P > m / 2$, density $\ln 2 \approx 69.3\%$ of $\mathcal{M}_m$, with arbitrarily squarefull cofactor $R = F_1 / P$), plus arbitrary $\beta(b)$-weighted and row-$L^1$ bounds on the local phase `localPhiSimpleK P M`:

| Result | Previous (`Part27*` / `Part29d`) | New (`Part31`) |
|---|---|---|
| Single irreducible fibre $P \in \mathcal{I}_m$ ($L = 1$) | $O_q((\log m)/m)$ averaged over $\mathcal{I}_m$ (`Part29d`) | **Pointwise** $\le q^{-\lfloor(m+1)/2\rfloor} + 3 (m+1)^{1/8} q^{-\lfloor(m+2)/4\rfloor / 8} = O(m^{1/8} q^{-m/32})$ for **every** $P \in \mathcal{I}_m$, uniform in $q$ |
| Rough composite fibre $F_1 = P \cdot R$, $\deg P = m - r_0 > m/2$ ($L = 1$) | — | **Pointwise** $\le q^{-\lfloor(m+1)/2\rfloor} + 3 (m+1)^{1/8} q^{-S(m, r_0) / 8}$ for **every** such $F_1$ (arbitrarily squarefull $R$), peaking at $q^{-m/24}$ near $\deg P \approx \frac{2}{3} m$ |
| Arbitrary $\beta$-weighted / row-$L^1$ local phase $\sum_{b \in V_B} |\sum_{a \in V_A} \chi_P(a, b)|$ | — | Unconditional power saving breaking the $q^{m/2}$ Pólya–Vinogradov barrier on average over $b \in V_B$ |
| Analytic / algebraic geometry prerequisites | — | **None**: zero Weil bounds, zero $\ell$-adic cohomology, zero sum-product input |

### Method Lineage, Attribution, and Honest Scope Boundaries

- **Upstream & classical credit**:
  - The reduction of $\mu_K((a^2 + X b^2)^2 + X F_1^2)$ to the local cubic-reciprocal Artin–Schreier phase $\chi_{F_1, P}(a, b)$ and CRT factorization is entirely upstream `Part1`–`Part27*` (Double-Frobenius localization and pure char-2 Berlekamp–Dalén trace phases).
  - The analytic amplification mechanism—multiplicative shifts $a \mapsto a + u R w$ followed by iterated Cauchy–Schwarz to an even moment ($2k = 8$) of a reciprocal additive character sum $\sum_{w \in W} \psi(\zeta/(\xi + w))$—sits in the classical **Burgess (1962) / Karatsuba (1995)** multiplicative-shift amplification and **Bourgain–Garaev (2014)** reciprocal-sum moment lineage. What is new here is exploiting the exact simultaneous $\mathbb{G}_m$-dilation invariance of the Double-Frobenius cubic-reciprocal phase, pairing cubic root counting with degree-$< m_P$ polynomial Bézout lifting for $M_2$, freezing all non-$P$ CRT factors (including squarefull parts) via $R$-periodicity, and closing the 8th moment purely by characteristic-2 parity cancellation + degree-$\le 7$ root counting with zero Weil bounds.
- **Why this is distinct from Weil's Riemann Hypothesis (1948)**: Over $\mathbb{F}_q[X]$, classical $L = 1$ sums of $\mu_K$ in short intervals and arithmetic progressions already enjoy $O(q^{(1/2 + \varepsilon)n})$ cancellation via Weil's RH for Dirichlet/Hayes $L$-functions. By contrast, a fixed Frobenius fibre $\{F_0^2 + X F_1^2 : \deg F_0 \le m\}$ is a **sparse $X^{1/2}$ coordinate subspace** of $\mathcal{M}_{2m+1}$ (density $q^{-m}$), where Dirichlet/Hayes $L$-function methods do not apply directly. Moreover, the argument here uses no Weil bounds at all.
- **Boundary at $L \ge 2$**: For a single shift ($L = 1$), the local Artin–Schreier phase $\psi(\mathrm{tr}_{E/\mathbb{F}_2}((b + \sigma d)^3 / (d^2 (a + \sigma^2 b))))$ has a **single** simple pole at $a + \sigma^2 b = 0$, which admits exact $\mathbb{G}_m$-dilation invariance $(a + \sigma^2 b, (b + \sigma d)^3 / d^2) \mapsto u^{-1} \cdot (a + \sigma^2 b, (b + \sigma d)^3 / d^2)$ when shifting $a \mapsto a + u R w$. At $L = 2$ (e.g. $F$ and $F + 1$), two distinct poles at $x = 0$ and $x = 1$ break $\mathbb{G}_m$ dilation symmetry; extending pointwise power saving to $L \ge 2$ on single irreducible fibres remains open.

---

## 2. Proof Architecture (Elementary 8th-Moment Polynomial Dilation Collapse)

Let $F_1 = P \cdot R \in \mathcal{M}_m(K)$ with $P$ monic irreducible of degree $m_P = m - r_0 > m / 2$ (so $P \nmid R$ automatically, hence $P \parallel F_1$ and $\mathrm{sqfullPartK}(F_1) \mid R$). Write $F_0 = a^2 + X b^2$ with $a \in V_A := \mathrm{degreeLT}\,K\,\alpha$ ($\alpha = \lfloor(m+2)/2\rfloor$) and $b \in V_B := \mathrm{degreeLT}\,K\,\beta$ ($\beta = \lfloor(m+1)/2\rfloor$), so $\alpha + \beta = m + 1$.

### Step 1: Exact CRT Factorization and $R$-Periodic Cofactor Freezing

By `Part27b2C.single_crt_split_of_sign_K`,
$$\mu_K((a^2 + X b^2)^2 + X (P R)^2) = \mathrm{oddInfSignK}(K, m) \cdot g_{P, R}(a, b) \cdot \chi_{P R, P}(a, b),$$
where $\chi_{P R, P}(a, b) = \mathbf{1}_{a + \sigma^2 b \neq 0 \bmod P} \cdot (-1)^{\mathrm{tr}_{E/\mathbb{F}_2}((b + \sigma d)^3 / (d^2(a + \sigma^2 b)))}$ in $E := K[X]/(P)$ ($|E| = q^{m_P}$, $d = \mathrm{dLocalK}(P, P R) \neq 0$), and the cofactor weight
$$g_{P, R}(a, b) := \mathrm{chiSingleHcanK}(P R, 0, (a, b)) \prod_{Q \in \mathrm{irredSuppK}(\mathrm{sqfreePartK}(P R)) \setminus \{P\}} \mathrm{chiMultiPK}(P R, \{0\}, Q, (a, b))$$
satisfies $|g_{P, R}(a, b)| \le 1$ and strict $R$-periodicity $g_{P, R}(a + R k, b) = g_{P, R}(a, b)$ (`roughCofactorWeightK_periodic`, combining `Part27b2C.chiSingleHcanK_periodic` via $\mathrm{sqfullPartK}(P R) \mid R$ and `Part27a3A.chiMultiPK_modByMonic` via $Q \mid R$).

### Step 2: Degenerate-Row Split and Exact Polynomial Dilation Shift

At most one $b \in V_B$ satisfies $b + \sigma d = 0$ in $E$ (since $\beta \le m_P$), contributing $\le q^\alpha$. On $V_B^* := \{b \in V_B : b + \sigma d \neq 0\}$, choose $h \ge 0$ with $h + \alpha \le m_P$ and $h + r_0 \le \alpha$. For every $u \in \mathcal{M}_h(K)$ and $w \in V_{\alpha - h - r_0}$, we have $u R w \in V_A$, so shifting $a \mapsto a + u R w$ leaves the inner sum over $a \in V_A$ invariant, leaves $g_{P, R}(a, b)$ strictly unchanged, and collapses the local phase via $\mathbb{G}_m$ dilation:
$$q^{\alpha - r_0} S^* = \sum_{(a, b, u) \in V_A \times V_B^* \times \mathcal{M}_h} g_{P, R}(a, b) \cdot T_{\mathrm{rec}}\!\big(\Phi(a, b, u)\big),$$
where
$$\Phi(a, b, u) := \left(\frac{a + \sigma^2 b}{u},\; \frac{(b + \sigma d)^3}{d^2 u}\right) \in E \times E, \qquad T_{\mathrm{rec}}(\xi, \zeta) := \sum_{w \in W_E} \mathbf{1}_{\xi + w \neq 0} \, (-1)^{\mathrm{tr}_{E/\mathbb{F}_2}(\zeta / (\xi + w))},$$
and $W_E := \{R w \bmod P : w \in V_{\alpha - h - r_0}\} \subset E$ has exact cardinality $q^{\alpha - h - r_0}$ (since $P \nmid R$ and $\alpha - h - r_0 \le m_P$).

### Step 3: Three-Step Cauchy–Schwarz, $M_2$ Collision Bound, and Elementary 8th Moment

Let $\nu(z) := \#\{(a, b, u) \in V_A \times V_B^* \times \mathcal{M}_h : \Phi(a, b, u) = z\}$. Three applications of Cauchy–Schwarz (`sum_mul_pow_eight_le`) give
$$(q^{\alpha - r_0} |S^*|)^8 \le \left(\sum_{z \in E \times E} \nu(z)\right)^6 \left(\sum_{z \in E \times E} \nu(z)^2\right) \left(\sum_{z \in E \times E} |T_{\mathrm{rec}}(z)|^8\right) =: M_1^6 M_2 M_T.$$

1. **First moment**: $M_1 = |V_A| |V_B^*| |\mathcal{M}_h| \le q^{\alpha + \beta + h}$.
2. **Second moment (`dilation_collision_M2_le`)**: A collision $\Phi(a_1, b_1, u_1) = \Phi(a_2, b_2, u_2)$ gives:
   - $(b_2 + \sigma d)^3 = (b_1 + \sigma d)^3 u_2 / u_1$ in the field $E$, which has $\le 3$ solutions $b_2 \in V_B^*$ for each $(u_1, u_2, b_1)$ (`card_cube_eq_le_three`);
   - $u_2 a_1 + u_1 a_2 \equiv \sigma^2(u_2 b_1 + u_1 b_2) \pmod P$; since $\deg(u_2 a_1 + u_1 a_2) < h + \alpha \le m_P$, this lifts to an **exact polynomial equality** $u_2 a_1 + u_1 a_2 = R_0$ in $K[X]$, which for $g = \gcd(u_1, u_2)$ has $\le q^{\alpha - h + \deg g}$ solutions (`card_linear_poly_eq_le`).
   Summing over monic $g$ of degree $0 \le d_g \le h$ yields the exact bound
   $$M_2 \le 3 (h + 1) q^{\alpha + \beta + h}.$$
3. **Elementary 8th moment (`sum_reciprocal_char_pow_eight_le`)**: Summing $\zeta \in E$ first via orthogonality collapses $|T_{\mathrm{rec}}(\xi, \zeta)|^8$ to counting $(\xi, w_1, \dots, w_8) \in E \times W_E^8$ with $\xi + w_j \neq 0$ and $\sum_{j=1}^8 (\xi + w_j)^{-1} = 0$ in characteristic $2$:
   - **Even-multiplicity tuples** (`card_even_fibres_le`): each value appears an even number of times (so terms cancel identically in char $2$), contributing $\le 7 \cdot 5 \cdot 3 \cdot |W_E|^4 = 105 |W_E|^4$ tuples for each $\xi \in E$, i.e. $\le 105 |E| |W_E|^4$.
   - **Non-even tuples** (`card_reciprocal_sum_zero_le`): clearing denominators of the reduced non-empty odd-multiplicity support $S$ produces a **nonzero** polynomial of degree $\le |S| - 1 \le 7$ in $\xi$, giving at most $7$ roots $\xi \in E$ per tuple $(w_1, \dots, w_8) \in W_E^8$, i.e. $\le 7 |W_E|^8$.
   Multiplying by $|E|$ from the $\zeta$-sum gives
   $$M_T \le |E| \cdot \left(105 |E| |W_E|^4 + 7 |W_E|^8\right).$$

### Step 4: Optimal Parameter Choice Across All of $\deg P > m / 2$

Canceling $q^{8(\alpha - r_0)}$ leaves the two exponents $E_1 = 2 m_P + 3\alpha + 7\beta + 3 h + 4 r_0$ and $E_2 = m_P + 7\alpha + 7\beta - h$ against $8(m + 1)$. Choosing $h := \lfloor(m + 2 - 3 r_0) / 4\rfloor$ (automatically $h = 0$ when $3 r_0 > m + 2$) satisfies $h + \alpha \le m_P$, $\beta \le m_P$, $h + r_0 \le \alpha$ for **every** $m \ge 4$ and $r_0 \le \lfloor(m - 1)/2\rfloor$, and yields the saving numerator
$$S(m, r_0) := \min\!\left(\left\lfloor\frac{m + 2 - 3 r_0}{4}\right\rfloor + r_0 + 1,\; m + 3 - 2 r_0\right),$$
satisfying:
- $4 \, S(m, r_0) \ge m + 3 + r_0$ for $3 r_0 \le m + 2$ (peaking at $S \approx m / 3$, i.e. $q^{-m/24}$, at $\deg P \approx \frac{2}{3} m$),
- $S(m, r_0) = m + 3 - 2 r_0 \ge 4$ for $m + 2 < 3 r_0$ and $2 r_0 < m$ (giving $q^{-\varepsilon m / 4}$ whenever $\deg P \ge (1/2 + \varepsilon) m$).

---

## 3. Lean 4 Module & Audited Headline Theorems

`lean/Char2Chowla/Part31SingleIrredDilationFq.lean` imports only `Char2Chowla.Part27b2DCompleteChowlaFq` and is wired append-only into `lean/Char2Chowla.lean` and `lean/Char2Chowla/AxiomsCheck.lean` (20 audited declarations, all strictly depending on `{propext, Classical.choice, Quot.sound}`):

- **Core engine (5)**: `sum_mul_pow_eight_le`, `card_even_fibres_le`, `card_reciprocal_sum_zero_le`, `sum_reciprocal_char_pow_eight_le`, `dilation_collision_M2_le`
- **Local phase weighted & row-$L^1$ bounds (5)**: `thm_localPhiSimpleK_cofactor_nondeg_weighted_pow8`, `thm_localPhiSimpleK_cofactor_weighted_bound`, `thm_localPhiSimpleK_nondeg_weighted_pow8`, `thm_localPhiSimpleK_weighted_bound`, `cor_localPhiSimpleK_row_L1_bound`
- **Single irreducible fibre (4)**: `muK_single_irred_eq_oddInfSign_mul_chiLocal1K`, `thm_single_irred_oddFibreSumK_power_saving`, `cor_single_irred_oddFibreSum_ZMod2`, `cor_single_irred_oddFibreSum_GaloisField`
- **Rough-composite $> 1/2$-rough fibre (6)**: `roughSavingExp_ge_quarter`, `roughSavingExp_eq_tail`, `muK_rough_composite_factorization`, `thm_rough_composite_oddFibreSumK_power_saving`, `cor_rough_composite_oddFibreSum_ZMod2`, `cor_rough_composite_oddFibreSum_GaloisField`

---

## 4. Verification

- **Lean 4.36.0 canonical build**: `lake --wfail build` inside `lean/` compiles all 136 `Part*` modules plus `Char2Chowla` and `AxiomsCheck` with 0 errors and 0 warnings.
- **Axiom release gate**: `python3 -B -I verify_axioms.py` inside `lean/` confirms 0 occurrences of `sorry`/`admit` across all 136 part files and verifies all 1,507 `#print axioms` declarations depend solely on `{propext, Classical.choice, Quot.sound}`.
- **Pure-stdlib numerical verification**: `python3 -B -I python/verify_part31_single_irred_dilation.py` independently verifies exact CRT factorization, $R$-periodicity, 8th-moment reciprocal character bounds, $M_2$ dilation collisions, row-$L^1$ bounds, and single-irreducible / rough-composite fibre bounds over both $\mathbb{F}_2[X]$ and $\mathbb{F}_4[X]$.
