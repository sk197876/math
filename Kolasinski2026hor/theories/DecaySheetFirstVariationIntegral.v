(** Kolasiński, Lemma 9.18. Pull the first variation of one
    measurable sheet back to its base and apply Menne 2.6. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanRectangularAdjoint NormDifferentialUP RealNormUP RectifiableSetUP EuclideanJacobianMeasurable
  EuclideanLebesgueDimensions HausdorffMeasure LipschitzUP ParametricAreaIntegrand NonparametricAreaIntegrand
  MeasureUP MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  MeasureRestriction MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere RestrictedIntegralIdentity
  SummableRealFunctionUP PartialFunctionUP PartialZeroExtension TopologicalBorel BorelFunctionUP
  BorelFunctionBasic RealMetricBackground CompactSupportFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds
  AllardFirstVariation AllardFirstVariationFunctional.
From Menne2012 Require Import GraphVariationWeightedTrace.
From Simon1983 Require Import ChartAreaPullback.
From MK2 Require Import AreaIntegrand AreaIntegrandGraph Section8LemmaSetting DecayComparisonFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetFirstVariationIntegral.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation area := (@mk2_7_2_area_integrand R k l).
Variables (T : GA) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (A : set (X k)) (u : X k -> X l) (D : X k -> Hom (E k) (E l)).
Local Notation chart := (fun x : X k => (j x+i (u x):X n)).
Local Notation M := (chart @` A).
Local Notation J x := (area (D x)).
Local Notation W := (@set_varifold R n k M).
Variable S : X k -> GA.
Variables (Z : E n -> E n) (DZ : E n -> Hom (E n) (E n)) (Dh : X k -> Hom (E k) (E l)).
Variables (N : Hom (E k) (E l) -> R) (F : X k -> Hom (Hom (E k) (E l)) R^o).
Local Notation tilt := (@simplified_first_variation_integrand R n k DZ).

Theorem mk2_9_18_sheet_first_variation_integral :
  mk2_8_2_projections T p q -> is_metric_lipschitz setT chart ->
  measure_measurable L A -> measure_measurable H M -> @is_locally_rectifiable_set R n k M ->
  (forall x, A x -> partial_function_graph (extended_euclidean_jacobian chart) x (J x)%:E) ->
  (forall x, A x -> partial_function_graph (@approximate_tangent_plane R n k (measure_restrict H M))
    (chart x) (S x)) ->
  (forall x z, A x -> (set_val (S x) : Hom (E n) (E n)) z = z <->
    exists y, (j+hom_comp i (D x)) y = z) ->
  is_first_variation_test_field setT Z DZ ->
  (forall x, A x -> DZ (chart x) = hom_comp i (hom_comp (Dh x) p)) ->
  is_real_norm N -> (forall x, A x -> has_norm_differential N abs setT area (D x) (F x)) ->
  is_measure_subset_integral L A (real_total_integrand (fun x => F x (Dh x))) (first_variation W DZ)%:E.
Proof.
move=> frame lips measured_A measured_M rect_M jacobian tangent fixed test vertical norm_N df.
have measure_H := @hausdorff_measure_is_measure R (X n) k.
have dimension : (k <= n)%N := leq_addr _ _.
have [_ [_ [_ [_ [pj [qi [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have projection x : p (chart x) = x by rewrite (linD (hom_linear p)) pj pi0 addr0.
have injective_chart x y : A x -> A y -> chart x = chart y -> x = y.
  by move=> _ _ same; rewrite -(projection x) -(projection y) same.
have is_W := @set_varifold_is_varifold R n k M rect_M.
have on_W := @first_variation_integral R n k W Z DZ is_W test.
have borel_tilt : @is_borel_function GB (real_line_metric R) tilt :=
  @continuous_borel_function GB (real_line_metric R) tilt (@first_variation_integrand_K R n k Z DZ test).1.
have on_M := (@set_varifold_integral R n k M tilt dimension rect_M borel_tilt _).1 on_W.
pose local z := tilt (z,S (p z)).
have local_M : is_measure_integral (measure_restrict H M) (real_total_integrand local) (first_variation W DZ)%:E.
  apply: (@measure_integral_almost_equal R (X n) (measure_restrict H M)
    (measure_restrict_is_measure measure_H M) _ _ _ on_M).
  apply/(restricted_almost_everywhere_iff H M).
  apply: (measure_almost_everywhere_mono measure_H _ (measure_almost_everywhere_true measure_H)).
  move=> z _ [x Ax <-].
  exists (tilt (chart x,S x))%:E; split.
  - by exists (S x); split=> //; exact: tangent x Ax.
  by rewrite real_total_integrand_graph /local projection.
have local_subset := (@restricted_integral_zero_extension_iff R (X n) H measure_H M _ _ measured_M).1 local_M.
have pulled := (@simon_7_1_chart_area_pullback R k n chart A (fun x => J x) local
  (first_variation W DZ)%:E lips measured_A injective_chart jacobian).1 local_subset.
have weighted x : A x -> local (chart x)*J x = F x (Dh x).
  move=> Ax.
  have df_area : has_norm_differential N abs setT
      (nonparametric_integrand (@parametric_area_integrand R n k) (0:E n)) (D x) (F x).
    have same : nonparametric_integrand (@parametric_area_integrand R n k) (0:E n) = area.
      by apply: funext=> v; exact: mk2_7_3_area_nonparametric.
    by rewrite same; exact: df x Ax.
  have formula := @menne2012_2_6_graph_variation_integrand R k l n p q (D x) (Dh x) DZ
    (chart x,S x) N (F x) pj qi pi0 (fun z => fixed x z Ax) (vertical x Ax) norm_N df_area.
  rewrite (mk2_7_3_area_nonparametric (0:E n)) in formula.
  by rewrite /local projection mulrC; exact formula.
apply: (@measure_integral_graph_equivalent R (X k) L _ _ _ _ pulled)=> x y.
case: (pselect (A x))=> Ax.
- by rewrite !(partial_function_zero_extension_on _ _ _ Ax) !real_total_integrand_graph weighted.
by rewrite !partial_function_zero_extension_off.
Qed.

End DecaySheetFirstVariationIntegral.
