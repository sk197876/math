(** Giusti (2003), Theorem 10.3, p. 353, and Gilbarg–Trudinger
    (2001), (7.16), p. 149. Restrict a weak derivative to a chart
    patch or the overlap of two patches by extending its tests
    by zero into the original open set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral MeasureIntegralGraphEquivalence RestrictedFunctionMeasurability
  PartialFunctionUP PartialZeroExtension SummableRealFunctionUP
  Distributions SmoothTestEvaluation SymmetricMultiIndices SymmetricMonomialTuples
  DistributionIteratedDerivative SmoothDirectionalDerivativeUP TestZeroExtensionSealed
  TestZeroExtensionLaws TestZeroExtensionDirectional.
From GT2001 Require Import WeakDerivative.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryWeakDerivativeRestriction.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation basis := (@coordinate_basis R m).
Variables (U V : set X).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall x, V x -> norm_domain_interior NX V x)
  (hUV : U `<=` V).
Local Notation E W hW := (@distribution_smooth_space R X R^o NX NS GX GS W hW).
Local Notation ev W hW := (@distribution_smooth_value R X R^o NX NS GX GS W hW).
Local Notation hE W hW := (@distribution_smooth_laws R X R^o NX NS GX GS W hW).
Local Notation D W hW := (@distribution_smooth_derivatives R X R^o NX NS GX GS W hW).
Local Notation hD W hW := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS W hW).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation Q1 W hW w := (@distribution_test_directional_derivative R X R^o NX NS GX GS W hW
  (E W hW) (ev W hW) (hE W hW) (D W hW) (hD W hW) w).
Local Notation Q W hW := (@distribution_test_iterated_derivative R X R^o NX NS GX GS W hW
  (E W hW) (ev W hW) (hE W hW) (D W hW) (hD W hW)).
Local Notation L := (@TestZeroExtension.operator R X R^o NX NS GX GS U V hV hUV
  (E U hU) (E V hV) (ev U hU) (ev V hV) (hE U hU) (hE V hV)).
Local Notation hL := (@TestZeroExtension.laws R X R^o NX NS GX GS U V hV hUV
  (E U hU) (E V hV) (ev U hU) (ev V hV) (hE U hU) (hE V hV)).
Local Notation Int W f a := (is_measure_subset_integral Leb (W : set T) (real_total_integrand f) a%:E).

Lemma giusti_10_3_test_extension_iterated s (theta : DT U hU) :
  Q V hV s (L theta) = L (Q U hU s theta).
Proof.
elim: s=> [|w s ih].
- by rewrite /= !hom_of_linearE.
change (Q1 V hV w (Q V hV s (L theta)) = L (Q1 U hU w (Q U hU s theta))).
rewrite ih.
symmetry.
exact: (@test_zero_extension_directional_commutes R X R^o NX NS GX GS U V hU hUV
  (E U hU) (E V hV) (ev U hU) (ev V hV) (hE U hU) (hE V hV)
  (D U hU) (D V hV) (hD U hU) (hD V hV) L hL hV w (Q U hU s theta)).
Qed.

Lemma giusti_10_3_integral_small_test (theta : DT U hU) (u : X -> R) b :
  Int V (fun x => u x*tv V hV (L theta) x) b <->
  Int U (fun x => u x*tv U hU theta x) b.
Proof.
have e x : tv V hV (L theta) x = tv U hU theta x :=
  @test_zero_extension_value R X R^o NX NS GX GS U V (E U hU) (E V hV)
    (ev U hU) (ev V hV) (hE U hU) (hE V hV) L hL theta x.
have ePair : (fun x => u x*tv V hV (L theta) x) = fun x => u x*tv U hU theta x.
  by apply: funext=> x; rewrite e.
rewrite ePair.
pose f := real_total_integrand (fun x : T => u x*tv U hU theta x).
pose F W := partial_function_zero_extension 0%E (W : set T) f.
have eGraph x z : partial_function_graph (F V) x z <-> partial_function_graph (F U) x z.
  rewrite /F.
  rewrite !partial_function_zero_extension_graph.
  case: (pselect (U x))=> hx.
  - have hv := @hUV x hx.
    tauto.
  have hz : tv U hU theta x = 0.
    exact: (@smooth_test_value_outside R X R^o NX NS GX GS U (E U hU) (ev U hU) (hE U hU) theta x hx).
  have hGraph : partial_function_graph (real_total_integrand (fun y : T => u y*tv U hU theta y)) x z <-> z=0%E.
    rewrite real_total_integrand_graph.
    have e0 : ((u x*tv U hU theta x)%:E) = 0%E by rewrite hz mulr0.
    by rewrite e0; split=> [<-|->].
  rewrite hGraph.
  case: (pselect (V x))=> hv; tauto.
split.
- exact: (@measure_integral_graph_equivalent R T Leb (F V) (F U) b%:E eGraph).
exact: (@measure_integral_graph_equivalent R T Leb (F U) (F V) b%:E (fun x z => iff_sym (eGraph x z))).
Qed.

Theorem giusti_10_3_weak_derivative_restrict j (alpha : symmetric_indices m j) (u w : X -> R) :
  @has_weak_derivative R m V hV j alpha u w ->
  @has_weak_derivative R m U hU j alpha u w.
Proof.
move=> [hu hw hW].
have hLocal (f : X -> R) : @locally_integrable R m V f -> @locally_integrable R m U f.
  move=> [hF hLoc]; split.
  - have hMeas := measurable_function_for_restricted_measure
      (measure_restrict_is_measure hLeb V) U hF.
    have e : measure_restrict (measure_restrict Leb V) U = measure_restrict Leb U.
      have eVU : V `&` U = U.
        apply/seteqP; split=> x; first by move=> [_ hx].
        by move=> hx; split; [exact: @hUV x hx | exact: hx].
      by apply: funext=> S; rewrite /measure_restrict setIA eVU.
    by rewrite e in hMeas.
  move=> C hC hCU.
  exact: (hLoc C hC (subset_trans hCU hUV)).
split; [exact: hLocal hu | exact: hLocal hw | ].
move=> theta.
have [a [ha hb]] := hW (L theta).
rewrite giusti_10_3_test_extension_iterated in ha.
exists a; split.
- exact: (giusti_10_3_integral_small_test _ _ _).1 ha.
exact: (giusti_10_3_integral_small_test _ _ _).1 hb.
Qed.
End BoundaryWeakDerivativeRestriction.
