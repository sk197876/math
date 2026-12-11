# Divergences from the source and the blueprint

Each entry records a statement of the formalisation that differs from
Hajłasz (2000), Theorem 12 and the first paragraph of the proof of
Lemma 10, pp. 236–238, or from the blueprint
(`blueprint/hajlasz_blueprint.tex`), and gives the reason.

## Hypotheses

- **Exponent.** Every result assumes `1 < p`. Hajłasz allows
  $1 \le p < \infty$; Kolasiński's manuscript uses $p = n \ge 2$. The
  formalised Poincaré inequality on balls,
  `gt_7_45_weak_interior_ball_mean_poincare` (Gilbarg and Trudinger,
  (7.45), p. 164), assumes `1 < p`. Its case $p = 1$,
  `gt_7_45_weak_interior_ball_mean_poincare_lone`, assumes that the
  function is in $L_2$ on the larger ball, which a $W^{1,1}$ function
  need not satisfy.
- **The map.** The map is any `f : R^n -> R^m` with
  `is_vector_sobolev_map hU p f Df` on `domain setT`
  (`GT2001/theories/SobolevVectorMaps.v`). The given `Df` is a fixed
  representative of the weak differential. The Jacobian is
  `euclidean_linear_jacobian n (Df x)`, that is
  $\|\textstyle\bigwedge_n Df(x)\|$ of Federer 3.2.1, p. 241. For
  $n \le m$ this equals Hajłasz's $|Jf(x)|$, (3), p. 229.

## The decomposition (Theorem 12, first assertion)

- **Maximal function.** Hajłasz uses $M|\nabla f|$ and its finiteness
  almost everywhere by the maximal theorem. The formalisation uses the
  sets $E_t$ of `hajlasz_maximal_bound`: $x \in E_t$ if and only if
  $\|\,|\nabla u|\,\|_{L_p(U(x,s))} \le t\,(\alpha(n)s^n)^{1/p}$ for
  $0 < s < \infty$, that is $(M|\nabla u|^p)(x)^{1/p} \le t$. The
  finiteness almost everywhere (`hajlasz_maximal_finite_ae`) follows
  from the Lebesgue points of $|\nabla u|^p$ (Federer 2.9.9,
  pp. 156–157) and the global $L_p$ bound. The maximal theorem is not
  used. Reason: the formalised (7.45) has the exponent $p$ on both
  sides.
- **Pointwise inequality.** Hajłasz quotes the pointwise inequality
  from Bojarski and Hajłasz without proof and with an unspecified
  constant. The formalisation proves it by telescoping at Lebesgue
  points (`hajlasz_mean_telescoping`, `hajlasz_pointwise_inequality`),
  with the constant $2^{2n+4}$. The exceptional set consists of the
  points that are not Lebesgue points of $u$ with respect to the
  centred closed balls (`measure_lebesgue_set` of Federer 2.9.9).
- **Omitted parts of Lemma 10.** The approximation statements (1) and
  (2) of Lemma 10 and the truncation $\bar f_t$ are not formalised; the
  proof of Theorem 12 does not need them.
- **Indexing.** The sets are indexed from $0$: $F_0 \subseteq F_1
  \subseteq \cdots$. The Lipschitz condition is
  `is_metric_lipschitz (F i) f` for the Euclidean metric of $\mathbf R^m$.
  If $n = 0$, the formalisation takes $F_i = \mathbf R^0$.

## The area formula (Theorem 12, second assertion)

- **Arbitrary sets.** The area formula is stated for every family of
  closed sets $F_0 \subseteq F_1 \subseteq \cdots$ with
  $\mathcal L^n(\mathbf R^n \setminus \bigcup_i F_i) = 0$ and $f|F_i$
  Lipschitzian for every $i$, not only for the family constructed in
  `hajlasz_theorem_12_closed_sets`. This is a generalisation.
- **Fibre sums.** The sum $\sum_{x \in f^{-1}\{y\} \setminus A} g(x)$
  is formalised as the sum over $f^{-1}\{y\}$ of the function equal
  to $0$ on $A$ and to $g$ off $A$ (`fibre_nonnegative_sum`, Federer
  2.5.10, p. 101). In the summable case it is the partial signed fibre
  sum `fibre_numerical_integrand` (Federer 2.1.1(4), p. 52, and
  2.5.10), as in the library's form of 3.2.3(2) and 3.2.5.
- **Form of the conclusion.** For non-negative $g$ the conclusion is
  the existence of $a \in \overline{\mathbf R}$ that is the integral of both
  sides; `is_measure_integral` includes the measurability of the
  integrand. For $g\,Jf$ summable the common value is real.
- **Lemma 6.2 of the blueprint (`hajlasz_jacobian_agreement`).** It is
  proved for every set $F \subseteq \mathbf R^n$, not only for closed sets,
  and it assumes only that $f$ is weakly differentiable
  (`has_vector_weak_differential`), not the $L_p$ conditions. Both are
  generalisations. The proof uses Gilbarg and Trudinger, Lemma 7.7,
  p. 152 (`gt_7_7_derivative_zero_level`), on the balls
  $U(0,k+1)$, together with the weak derivatives of bounded Lipschitzian
  functions, ibid., section 7.3, p. 151, and Rademacher's theorem,
  Federer 3.1.6, pp. 216–217.
- **No restriction on p in the area formula.** The statements
  `hajlasz_theorem_12_area_nonnegative` and
  `hajlasz_theorem_12_area_summable` do not assume `1 < p`; they use only
  the weak differentiability of $f$ and the given family $F_i$. The
  family exists by `hajlasz_theorem_12_closed_sets`, which assumes
  `1 < p`.
