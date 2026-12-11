(** Federer (1969), 5.2.4, pp. 537–538, Sobolev's inequality on
    the open Euclidean ball for maps into a Hilbert space. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanBallVolume
  InnerMetric InnerNorm InnerProductUP HilbertFormCompactness CoveringFamilyUP MetricClosedBalls
  ScalarInnerProduct InnerOwnNormTopology HomeomorphismUP NormMetricScaleContinuity
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralGraphEquivalence
  MeasureNonnegativeIntegral PartialExtendedOrderLoci RestrictedIntegralIdentity
  MeasureSubsetIntegral SummableRealFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialNormPower
  ExtendedRealOrderTopology ExtendedPositivePower RealPower RealPowerNaturalHausdorff
  BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct BorelRegularMeasureUP TopologicalBorel
  MeasurableFunctionUP ContinuousMultilinearUP NormClassOneUP NormHigherDifferentialUP
  NormClassHigherUP NormClassHigherFields NormHigherDifferential NormHigherDifferentialFields
  PartialFunctionExtensionUP PartialFunctionExtensionSealed RealMetricBackground
  EllipticL2 SobolevSquareIntegral SobolevDerivativeLengthOnBall
  SobolevTaylorConstants SobolevTaylorMeasurability SobolevTaylorFinite.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section SobolevTaylor.
Variables (R : realType) (m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hB).
Local Notation L := (@euclidean_lebesgue_measure R m).
Variable Y : lmodType R.
Variable C : Y -> Y -> R.
Hypothesis hC : is_inner_product C.
Local Notation NY := (inner_norm hC).
Variables (b : X) (r : R).
Local Notation A := (metric_open_ball b r).
Local Notation mu := (measure_restrict L A).
Local Notation hm := (measure_restrict_is_measure (euclidean_lebesgue_is_measure R m) A).
Variables Z : nat -> lmodType R.
Variable ev : forall i, {ffun 'I_i -> R_n R m} -> Hom (Z i) Y.
Variable ZN : forall i, Z i -> R.
Hypothesis hZ : forall i, is_continuous_multilinear_space NX NY (@ev i) (@ZN i).
Variable f : R_n R m -> Y.
Local Notation e := (@coordinate_basis R m).
Local Notation T := (real_line_metric R).
Local Notation scalarH := (inner_metric_space (scalar_inner_productP R)).
Local Notation g i D := (@sobolev_derivative_length_on_ball R (R_n R m) Y (Z (i%N))
  (@euclidean_inner_product R m) C hB hC m (i%N) e (@ev (i%N)) b r (D (i%N))).
Local Notation nrm i D := (elliptic_ball_l2_norm b r (partial_function_total
  (fun x : X => (g (i%N) D x : scalarH)))).

(** Source for [sobolev_bound_coefficient_positive]: the coefficient
    in the conclusion of Federer 5.2.4, p. 537, is positive at every
    positive radius. Thus an infinite L2 norm yields an infinite bound. *)
Lemma sobolev_bound_coefficient_positive i :
  (0 < r)%R -> (0 < sobolev_taylor_coefficient m i r)%R.
Proof.
move=> hr; rewrite /sobolev_taylor_coefficient; apply: mulr_gt0.
- rewrite invr_gt0 sqrtr_gt0.
  apply: mulr_gt0; first by rewrite ltr0n fact_gt0.
  exact: (euclidean_unit_ball_volumeE R m).2.
- exact: real_power_strictly_positive.
Qed.

(** Source for [sobolev_taylor_bound_for_fields]: Federer 5.2.4,
    pp. 537–538. For each actual differential field of a class-N
    function, use its symmetric Hilbert length and the L2 norm
    restricted to the ball. Finite and infinite norms are included. *)
Theorem sobolev_taylor_bound_for_fields k (D : forall i, R_n R m -> Z i) :
  (0 < r)%R -> (m < k.+1+k.+1)%N ->
  (forall i, (i<=k.+1)%N -> forall x, A x ->
    has_norm_higher_differential NX ev ZN A f i x (D i x)) ->
  (forall i, (i<=k.+1)%N -> norm_class_zero NX (@ZN i) A (D i)) ->
  (NY (f b))%:E <= \sum_(i < k.+2)
    (((2*k.+1%:R) * sobolev_taylor_coefficient m i r)%R)%:E * nrm i D.
Proof.
move=> hr hm2 hD hClass.
have hOpen : borel_set A := open_borel_set (metric_open_ball_open b r).
have hA := borel_regular_borel_measurable (euclidean_lebesgue_is_measure R m)
  (euclidean_lebesgue_borel_regular R m) hOpen.
have hBorel E : borel_set E -> measure_measurable mu E.
  move=>he; apply: measure_restrict_measurable.
  exact: (borel_regular_borel_measurable (euclidean_lebesgue_is_measure R m)
    (euclidean_lebesgue_borel_regular R m) he).
pose sq i := real_total_integrand (fun x => ((g i D x)^+2)%R).
pose q i := measure_lower_integral mu (sq i).
have hNorm i x : (0 <= g i D x)%R.
  exact: sobolev_derivative_length_on_ball_nonnegative.
have hData i (hi : (i<=k.+1)%N) :
    is_measure_integral mu (sq i) (q i) /\ 0 <= q i /\
    nrm i D = extended_positive_power (q i) (2%R^-1)%R.
  have hG : is_borel_function (g i D).
    exact: (@sobolev_derivative_length_on_ball_borel R (R_n R m) Y (Z i) _ C
      hB hC m i e (@ev i) (@ZN i) (hZ i) b r (D i) (hClass i hi)).
  have hGF : is_measure_measurable_function mu (sq i).
    apply: (@sobolev_borel_scalar_integrand_measurable R X mu hm hBorel).
    have hSq : (fun x:X => ((g i D x)^+2 : T)%R) =
        (fun x:X => ((g i D x)*(g i D x) : T)%R).
      by apply: funext=>x; rewrite expr2.
    rewrite hSq.
    exact (borel_finite_real_product hG hG).
  have hSign : measure_almost_everywhere mu (partial_extended_nonnegative_locus (sq i)).
    apply: (@measure_almost_everywhere_mono R X mu hm setT _ _
      (measure_almost_everywhere_true hm))=>x _.
    exists (((g i D x)^+2)%R)%:E.
    by rewrite /sq real_total_integrand_graph lee_fin sqr_ge0.
  have [hI hQ] := @nonnegative_measurable_function_integral R X mu hm (sq i) hGF hSign.
  split; first exact hI.
  split; first exact hQ.
  pose G := partial_function_total (fun x:X => (g i D x : scalarH)).
  have hBorelG : is_measure_measurable_function mu G.
    apply: (@sobolev_borel_total_measurable R X scalarH mu hm hBorel).
    have hIdent : continuous (fun t : T => (t : scalarH)).
      apply: (@metric_fixed_lipschitz_continuous R T scalarH _ 1 ler01)=>u v.
      by rewrite real_line_metric_distanceE inner_metric_distanceE scalar_inner_normE mul1r.
    exact: (borel_function_composition hG (continuous_borel_function hIdent)).
  have hPow : is_measure_integral mu
      (partial_norm_power (inner_norm (scalar_inner_productP R)) 2%R G) (q i).
    apply: (measure_integral_graph_equivalent _ hI)=>x z.
    rewrite /sq real_total_integrand_graph.
    split.
    - move=>hz; exists (g i D x); split=> //.
      by rewrite scalar_inner_normE (ger0_norm (hNorm i x)) real_power_natural_exponent.
    - move=>[y [hy hz]]; change (g i D x = y) in hy.
      by move: hz; rewrite -hy scalar_inner_normE (ger0_norm (hNorm i x)) real_power_natural_exponent.
  exact: (@elliptic_l2_norm_of_integral R X mu R^o _ (scalar_inner_productP R)
    G (q i) hm hBorelG hPow).
have hOrd (j : 'I_k.+2) : (j <= k.+1)%N by rewrite -ltnS; exact: ltn_ord.
case: (pselect (exists i : 'I_k.+2, q i = +oo))=> [[i hi]|hFin].
- have [hI [h0 hN]] := hData i (hOrd i).
  have hK : (0 < (2*k.+1%:R) * sobolev_taylor_coefficient m i r)%R.
    apply: mulr_gt0; last exact: sobolev_bound_coefficient_positive hr.
    by rewrite mulr_gt0 ?ltr0n.
  have hAll (j : 'I_k.+2) : 0 <= nrm j D.
    have [_ [_ hEq]] := hData j (hOrd j).
    rewrite hEq; exact: extended_positive_power_nonnegative.
  pose S := \sum_(j < k.+2 | j != i)
    (((2*k.+1%:R) * sobolev_taylor_coefficient m j r)%R)%:E * nrm j D.
  have hSum : 0 <= S.
    apply: sume_ge0=>j _; apply: mule_ge0; last exact: hAll.
    rewrite lee_fin; apply: mulr_ge0.
    + by rewrite mulr_ge0 ?ler0n.
    + exact: sobolev_taylor_coefficient_nonnegative.
  have hSumNe : S != -oo.
    apply/eqP=>hEq; by rewrite hEq leeNy_eq in hSum.
  by rewrite (bigD1 i) //= hN hi /extended_positive_power (gt0_muley (lte_tofin hK))
    -/S (addye hSumNe) leey.
- pose a i := Num.sqrt (fine (q i)).
  have ha i : (0 <= a i)%R := sqrtr_ge0 _.
  have hFinValue i (hi : (i<=k.+1)%N) : q i = (fine (q i))%:E.
    have [_ [h0 _]] := hData i hi.
    case he : (q i)=>[v| |] in h0 *.
    + by [].
    + exfalso; apply: hFin.
      have hi' : (i < k.+2)%N by rewrite ltnS.
      exists (Ordinal hi'); exact he.
    + by rewrite leeNy_eq in h0.
  have hReal i (hi : (i<=k.+1)%N) : (0 <= fine (q i))%R.
    have [_ [h0 _]] := hData i hi.
    by rewrite (hFinValue i hi) lee_fin in h0.
  have hS i (hi : (i<=k.+1)%N) :
      is_measure_subset_integral L A (sq i) (((a i)^+2)%R)%:E.
    have [hI [_ _]] := hData i hi.
    rewrite (hFinValue i hi) in hI.
    rewrite /a (sqr_sqrtr (hReal i hi)).
    exact: (restricted_integral_zero_extension_iff (euclidean_lebesgue_is_measure R m)
      (sq i) _ hA).1 hI.
  have hN i (hi : (i<=k.+1)%N) : nrm i D = (a i)%:E.
    have [_ [_ hN]] := hData i hi.
    by rewrite hN (hFinValue i hi) /extended_positive_power sobolev_square_root_power ?hReal.
  have hFinBound := @sobolev_taylor_finite_square_integrals R m Y C hC b r
    Z ev ZN hZ f D k a hr hm2 hD hClass ha hS.
  have hE : (\sum_(i < k.+2) (((2*k.+1%:R)*sobolev_taylor_coefficient m i r)%R)%:E *
      nrm i D) = (\sum_(i < k.+2) ((2*k.+1%:R)*sobolev_taylor_coefficient m i r*a i)%R)%:E.
    rewrite -sumEFin; apply: eq_bigr=>i _.
    by rewrite (hN i (hOrd i)) -EFinM.
  by rewrite hE lee_fin.
Qed.

(** Source for [sobolev_taylor_differential_field]: Federer 5.2.4,
    p. 537, takes the higher differential on the open ball. Use the
    exact sealed differential graph from 3.1.11 and extend its
    partial function by zero to express the restricted norm. *)
Definition sobolev_taylor_differential_field (i : nat) : R_n R m -> Z i :=
  @PartialFunctionExtension.value (R_n R m) (Z i)
    (@norm_higher_differential R (R_n R m) Y NX NY
      (inner_norm_real_norm hB) (inner_norm_real_norm hC) Z ev ZN hZ A f i) (0 : Z i)%R.

(** Source for [sobolev_taylor_inequality]: Federer 5.2.4,
    pp. 537–538. A function of class N on the open ball satisfies
    the Sobolev bound with precisely (2N [i! alpha(m)]^{-1/2}
    r^{i-m/2}) as the coefficient of its ith L2 derivative norm.
    The order N is represented here by k+1. *)
Theorem sobolev_taylor_inequality k :
  (0 < r)%R -> (m < k.+1+k.+1)%N ->
  norm_class_higher NX NY ev ZN A f k.+1 ->
  (NY (f b))%:E <= \sum_(i < k.+2)
    (((2*k.+1%:R)*sobolev_taylor_coefficient m i r)%R)%:E *
      nrm i sobolev_taylor_differential_field.
Proof.
move=> hr hm2 hClass.
have [D [hD hCClass]] := @norm_class_higher_fields R (R_n R m) Y NX NY
  (inner_norm_real_norm hB) (inner_norm_real_norm hC) Z ev ZN hZ A f k.+1 hClass.
have hNormEq i (hi : (i<=k.+1)%N) :
    g i sobolev_taylor_differential_field = g i D.
  apply: funext=> x; rewrite /sobolev_derivative_length_on_ball.
  case: (pselect (A x))=> hx //.
  have hDx : sobolev_taylor_differential_field i x = D i x.
    rewrite /sobolev_taylor_differential_field.
    apply: (@PartialFunctionExtension.laws (R_n R m) (Z i) _ (0 : Z i)%R x (D i x)).
    exact: (@norm_higher_differential_graph R (R_n R m) Y NX NY
      (inner_norm_real_norm hB) (inner_norm_real_norm hC) Z ev ZN hZ A f i x (D i x)).2
        (hD i hi x hx).
  by rewrite hDx.
have hBnd := sobolev_taylor_bound_for_fields hr hm2 hD hCClass.
have hSum : (\sum_(i < k.+2)
      (((2*k.+1%:R)*sobolev_taylor_coefficient m i r)%R)%:E *
        nrm i sobolev_taylor_differential_field) =
    \sum_(i < k.+2) (((2*k.+1%:R)*sobolev_taylor_coefficient m i r)%R)%:E * nrm i D.
  apply: eq_bigr=>i _.
  have hi : (i <= k.+1)%N by rewrite -ltnS; exact: ltn_ord.
  have hSame : (fun x:X => (g i sobolev_taylor_differential_field x : scalarH)) =
      (fun x:X => (g i D x : scalarH)) by rewrite (hNormEq i hi).
  by rewrite hSame.
by rewrite hSum.
Qed.
End SobolevTaylor.
