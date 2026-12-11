(** Federer (1969), 4.2.26, p. 430. The variation bound of a
    representative is equivalent to an almost-everywhere bound
    on a finite real density carried by a set of finite measure. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic RegularMeasureUP MeasureDensity MeasureDensityTransfer
  PartialFunctionBasic ExtendedRealOrderTopology SummableRealFunctionUP
  RealFiniteDensityIntegral NonnegativeDensitySetLowerBound
  NonnegativeDensitySetUpperBound MeasurableRealPairs.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuRepresentativeDensityBound.
Variable R : realType.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable k : X -> R.
Variable c : R.
Local Notation rho := (measure_with_density mu (real_total_integrand k)).

(** Source for [nu_density_bound_from_measure]: a pointwise excess
    produces a rational superlevel of positive measure and hence a
    violation of the representative bound in Federer 4.2.26, p. 430. *)
Lemma nu_density_bound_from_measure (C : set X) :
  (mu C < +oo)%E -> (forall x, ~ C x -> k x = 0) ->
  0 <= c -> (forall x, 0 <= k x) ->
  (forall A, (rho A <= c%:E * mu A)%E) ->
  measure_almost_everywhere mu [set x | k x <= c].
Proof.
move=> hFinite hOff hc hPos hBound.
pose F (q : rat) := [set x : X | ratr q <= k x].
pose D := [set q : rat | c < ratr q].
have hDensity := real_finite_density_total_laws (measure_with_density_laws
  mu (real_total_integrand k)).
have hNull q : D q -> mu (F q) = 0%E.
  move=> hq.
  have hq0 : 0 < (ratr q : R) := le_lt_trans hc hq.
  have hSub : F q `<=` C.
    move=> x hx; apply: contrapT => hn.
    move: hx; change (ratr q <= k x -> False).
    by rewrite hOff // leNgt hq0.
  have hFin : mu (F q) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative hm (F q))).
    exact: (le_lt_trans (measure_mono hm hSub) hFinite).
  have hPosE x : (0 <= (k x)%:E)%E by rewrite lee_fin.
  have hSet x : F q x -> ((ratr q)%:E <= (k x)%:E)%E.
    by move=> hx; rewrite lee_fin.
  have hLower := @nonnegative_density_set_lower_bound R X mu rho hm
    (fun x => (k x)%:E) (F q) (ratr q) hDensity hPosE hq0 hSet.
  have hComparison := le_trans hLower (hBound (F q)).
  pose a := fine (mu (F q)).
  have eA : mu (F q) = a%:E by rewrite /a fineK.
  have ha : 0 <= a by have := measure_nonnegative hm (F q); rewrite eA lee_fin.
  rewrite eA -!EFinM lee_fin in hComparison.
  have ha0 : a = 0.
    apply/eqP; rewrite eq_le ha andbT leNgt; apply/negP => ha'.
    have hAbove : c * a < ratr q * a by rewrite ltr_pM2r.
    by move: hComparison; rewrite leNgt hAbove.
  by rewrite eA ha0.
have hUnion := @measure_null_countable_union R X
  [the choiceType of (rat : Type)] mu hm D F (countableP D) hNull.
apply: (measure_null_subset hm _ hUnion) => x hx.
have hStrict : c < k x by rewrite ltNge; apply/negP.
have [q [hq hKq]] := @real_rationals_order_dense R c (k x) hStrict.
exists q; first exact: hq.
exact: ltW hKq.
Qed.

(** Source for [nu_density_bound_from_ae]: the pointwise density
    bound gives the original outer-measure bound on arbitrary
    sets in Federer 4.2.26, p. 430, by 2.4.10, p. 85. *)
Lemma nu_density_bound_from_ae :
  is_regular_measure mu -> 0 < c ->
  measure_almost_everywhere mu [set x | k x <= c] ->
  forall A, (rho A <= c%:E * mu A)%E.
Proof.
move=> hReg hc hAE A.
pose b := fun x => Num.min (k x) c.
have hAlmost : measure_almost_equal mu (real_total_integrand k)
    (real_total_integrand b).
  apply: (measure_almost_everywhere_mono hm _ hAE) => x hx.
  exists (k x)%:E; split; first by rewrite real_total_integrand_graph.
  by rewrite real_total_integrand_graph /b (min_idPl hx).
have hDensity := real_finite_density_total_laws
  (measure_density_almost_equal hm (measure_with_density_laws _ _) hAlmost).
apply: (@nonnegative_density_set_upper_bound R X mu rho hm
  (fun x => (b x)%:E) A c hReg hDensity hc) => x _.
by rewrite lee_fin /b ge_min lexx orbT.
Qed.
End NuRepresentativeDensityBound.
