# Source check: Chen, Chung, Hsiau and Yao (2008), Section 2 & Lemma 1 (`SchweinsbergCriterion`)

- **Bibliographic line:** M.-R. Chen, P.-S. Chung, S.-R. Hsiau and Y.-C. Yao,
  "On nonoptimality of bold play for subfair red-and-black with a rational-valued house limit,"
  *Journal of Applied Probability* **45** (2008), no. 4, 1024–1038.
  DOI: `10.1239/jap/1231340231` (`10.1017/S0021900200004952`, `Zbl 1154.91010`).
- **Open-access full text:** Cambridge Core Bronze Open Access PDF,
  https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0021900200004952
  (15 pages, pp. 1024–1038; `www.cambridge.org/robots.txt` explicitly sets
  `Allow: /core/services/aop-cambridge-core/content/view/`; PDF SHA-256
  `f16b51d9735d565377bb1c64ce7c761c10134261e678a3620714ce4fa3b00e3f`).
- **Status:** **Read in full** (pp. 1024–1038; Section 2 and Lemma 1, p. 1026, visually verified
  against the publisher PDF on 2026-12-03, confirming the earlier 2026-11-23 full-text read).

## Verbatim check of Section 2 and Lemma 1 (p. 1026)

On page 1026, Chen, Chung, Hsiau and Yao define the bold-play Markov chain with bold stake
$b(f) = \min\{f, 1 - f, \ell\}$ (eq. (4)), its win probability
$Q_{\ell,w}(f) = \mathrm{P}(X_i = 1 \text{ for some } i \ge 0 \mid X_0 = f)$, and the
reachability set (eq. (5))
$$S_\ell = \{f \in (0, 1) : \mathrm{P}(X_i = 1 - \ell \text{ for some } i \ge 0 \mid X_0 = f) > 0\}.$$
After recalling Schweinsberg's two increment bounds (i) and (ii) for any real
$0 < \ell < \frac{1}{2}$ and $0 < w < \frac{1}{2}$, p. 1026 states verbatim:

> For a given $0 < \ell < \frac{1}{2}$, suppose that there exists an $f \in (\ell, 1 - \ell)$
> such that $f - \ell \in S_\ell$ and $f + \ell \notin S_\ell$. Then, by (i) and (ii), for
> every $0 < w < \frac{1}{2}$, we have
> $$Q_{\ell,w}(f - \varepsilon) = w Q_{\ell,w}(f + \ell - \varepsilon) + (1 - w) Q_{\ell,w}(f - \ell - \varepsilon) < w Q_{\ell,w}(f + \ell - 2\varepsilon) + (1 - w) Q_{\ell,w}(f - \ell) \le U_{\ell,w}(f - \varepsilon)$$
> for sufficiently small $\varepsilon > 0$, from which the lemma below follows.
>
> **Lemma 1 ([5]).** *For a given $0 < \ell < \frac{1}{2}$, if there exists an $f \in (\ell, 1 - \ell)$ such that $f - \ell \in S_\ell$ and $f + \ell \notin S_\ell$, then (1) holds.*

Here eq. (1) on p. 1025 is $\{f \in (0, 1) : Q_{\ell,w}(f) < U_{\ell,w}(f)\} \neq \emptyset$
for all $0 < w < \frac{1}{2}$.

## Exact match to `CappedRedBlack.SchweinsbergCriterion`

`CappedRedBlack.SchweinsbergCriterion` encodes the exact displayed inequality on p. 1026 for
every real $0 < L < 1/2$, $w \in (0, 1/2)$, and $f \in (L, 1 - L)$ with $f - L \in S_L$ and
$f + L \notin S_L$: there exists $\varepsilon_0 > 0$ such that for all $\varepsilon \in (0, \varepsilon_0)$,
$$Q_{L, w}(f - \varepsilon) < w\,Q_{L, w}(f + L - 2\varepsilon) + (1 - w)\,Q_{L, w}(f - L).$$
The deduction of non-optimality (the $\le U_{L, w}(f - \varepsilon)$ step and eq. (1)) is
proved inside the Lean library rather than folded into the cited premise.

## Related open-access primary source (read in full)

- J. Schweinsberg, "Improving on bold play when the gambler is restricted,"
  *Journal of Applied Probability* **42** (2005), 321–333.
  Open-access preprint: https://arxiv.org/abs/math/0412362.
  Proposition 2.1 (parts 1–2) and Section 2.5 derive the exact same inequality for any
  $f \in (L, 1 - L)$ with $f - L \in S_L$ and $f + L \notin S_L$ and sufficiently small
  $\varepsilon > 0$.
