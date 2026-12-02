# Source check: Chen, Chung, Hsiau and Yao (2008), Lemma 1 (`SchweinsbergCriterion`)

- **Bibliographic line:** M.-R. Chen, P.-S. Chung, S.-R. Hsiau and Y.-C. Yao,
  "On nonoptimality of bold play for subfair red-and-black with a rational-valued house limit,"
  *Journal of Applied Probability* **45** (2008), no. 4, 1024–1038.
  DOI: `10.1239/jap/1231340231` · Publisher landing page:
  https://doi.org/10.1239/jap/1231340231 (Cambridge Core; full text paywalled).
- **Status:** `[to check]` — no legal open-access copy of the 2008 JAP article was found.

## Open-access sources tried (2026-12-01)

1. Local reference cache (lookup by DOI `10.1239/jap/1231340231`):
   no cached copy or open request.
2. arXiv search for `"nonoptimality of bold play rational house limit"`:
   0 hits (only Schweinsberg 2005, `arXiv:math/0412362`, is on arXiv).
3. OpenAlex search: HTTP 429 rate-limited until 2026-12-02T00:00:00Z.
4. Semantic Scholar search: HTTP 429 rate-limited.
5. Open web search for publisher/author/institutional OA PDFs (Cambridge Core, Project Euclid,
   arXiv, Academia Sinica / NTU): confirms the article is hosted only behind the Cambridge Core
   paywall (`doi:10.1239/jap/1231340231`), with no legal open-access full text found.

## Paper's own paraphrase (Draft 3, lines 599–606)

Because Chen et al. (2008), Lemma 1 could not be read verbatim from an open-access copy,
`CappedRedBlack.SchweinsbergCriterion` in `CappedRedBlack/Spec.lean` is matched directly to
our paper's paraphrase of Lemma 1 (Draft 3, lines 599–606), which itself summarizes the
application of Schweinsberg (2005), Proposition 2.1 and Section 2.5 (read in full from the
open-access arXiv version `arXiv:math/0412362`):

> Applied to $y = f \mp L$ this gives *Schweinsberg's criterion* [chen2008, Lemma 1]:
> for every $w \in (0, 1/2)$ and small $\varepsilon > 0$,
> $$w\,Q_{L, w}(f + L - 2\varepsilon) + \bar{w}\,Q_{L, w}(f - L) > Q_{L, w}(f - \varepsilon),$$
> so staking $L - \varepsilon$ at $f - \varepsilon$ beats capped bold play and
> $W_{\mathrm{opt}}(L) = \emptyset$.

## Related open-access primary source (read in full)

- J. Schweinsberg, "Improving on bold play when the gambler is restricted,"
  *Journal of Applied Probability* **42** (2005), 321–333.
  Open-access preprint: https://arxiv.org/abs/math/0412362.
  Proposition 2.1 (parts 1–2) and Section 2.5 derive the exact same inequality for any
  $f \in (L, 1 - L)$ with $f - L \in S_L$ and $f + L \notin S_L$ and sufficiently small
  $\varepsilon > 0$.
