(** Federer (1969), 4.3.4, p. 441. Give the derivative of
    a Lipschitz scalar function its bounded Baire representative
    as required for the contraction of 4.3.1, p. 435. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets reals topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormRegularity NormOpenDomainLaws NormDifferentialLipschitzBound
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric NormMetricScaleContinuity EuclideanOneCoordinate EuclideanOneNormDifferential
  EuclideanHomOperator EuclideanDifferentialOrientationContinuity
  EuclideanDifferentialObservables OpenLocalLipschitzCompact LipschitzUP LipschitzBasic
  TopologicalBorel BorelPartialTotalExtension RealBorelBaire PartialFunctionUP
  SlicePropertiesIntegral SliceScalarTrapezoidMap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceScalarDerivativeField.
Variable R : realType.
Local Notation Y := (R_n R 1%N).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation YI := (inner_metric_space (@euclidean_inner_productP R 1)).
Local Notation Op := (real_norm_metric_space (@euclidean_operator_norm_is_norm R 1 1)).
Local Notation p := (@euclidean_one_project R).
Local Notation e := (@euclidean_one_embed R).
Local Notation b := (e (1 : R)).
Local Notation Full := (@setT Y).
Local Notation coef D := (p (D b)).

(** Source for [slice_scalar_derivative_linear_shape]: the
    differential on the real line in Federer 4.3.4, p. 441,
    is multiplication by a scalar in the original coordinate
    of 2.6.5, p. 120. *)
Lemma slice_scalar_derivative_linear_shape (D : Hom Y Y) (v : Y) :
  D v = coef D *: v.
Proof.
have hBasis (z : Y) : z = p z *: b.
  apply: (can_inj (@euclidean_one_projectK R)).
  rewrite /euclidean_one_project /euclidean_one_embed !ffunE.
  change (z ord0 = z ord0 * (1:R)).
  by rewrite mulr1.
have hLinear : D (p v *: b) = p v *: D b.
  change (hom_as_linear D (p v *: b) = p v *: hom_as_linear D b).
  by rewrite linearZ.
rewrite (congr1 (fun z : Y => D z) (hBasis v)) hLinear.
rewrite {1}(hBasis (D b)) scalerA mulrC -scalerA.
by rewrite -(hBasis v).
Qed.

(** Source for [slice_scalar_derivative_field_exists]: the
    bounded Baire form D gamma in Federer 4.3.4, p. 441.
    Extend its Borel differential observable (3.1.1, p. 211)
    by zero, and retain the original Lipschitz bound as in
    the derivative estimate of 3.2.3, p. 244. *)
Lemma slice_scalar_derivative_field_exists (G : Y -> Y) :
  @is_metric_lipschitz R YT YT Full G ->
  exists Phi : Y -> R, @is_slice_bounded_baire_function R 1 Phi /\
  forall y (D : Hom Y Y), has_norm_differential NY NY Full G y D ->
    forall v, D v = Phi y *: v.
Proof.
move=> hG.
pose obs (D : Hom Y Y) : R := coef D.
pose d := @euclidean_differential_observable R 1 1 G obs.
have hCont : continuous (fun D : Op => (obs D : real_line_metric R)).
  have hP : continuous (fun y : YI => (p y : real_line_metric R)).
    apply: (@metric_fixed_lipschitz_continuous R YI (real_line_metric R) _ 1 ler01).
    by move=> y z; rewrite real_line_metric_distanceE inner_metric_distanceE slice_scalar_line_distance mul1r.
  move=> D; exact: continuous_comp (@euclidean_operator_point_continuous R 1 1 b D) (hP (D b)).
have hFull x (_ : Full x) := @norm_full_domain_interior R Y NY x.
have hZero := @norm_open_local_lipschitz_class_zero R Y Y NY NY hNY hNY Full G hFull
  (metric_lipschitz_is_local hG).
have hBorel V : @open (real_line_metric R) V -> @borel_set YT (partial_function_preimage d V).
  move=> hV.
  exact: (@euclidean_differential_observable_borel R 1 1 G obs hZero hCont V (open_borel_set hV)).
have [Phi [hActual [hDefault hPhi]]] := @borel_partial_total_extension_exists YT
  (real_line_metric R) d 0 hBorel.
have hAgree y D : has_norm_differential NY NY Full G y D -> Phi y = coef D.
  move=> hD; apply: hActual.
  apply/(@euclidean_differential_observable_graph R 1 1 G obs y (coef D)).
  by exists D.
exists Phi; split; last by move=> y D hD v; rewrite (hAgree y D hD) slice_scalar_derivative_linear_shape.
split; first exact: real_borel_function_baire hPhi.
have [L hL] := hG.
exists L; split; first exact: ltW hL.1.
move=> y; case: (pselect (partial_function_domain d y))=> hy.
- have [c hc] := hy.
  have [D [hD _]] := (@euclidean_differential_observable_graph R 1 1 G obs y c).1 hc.
  have hDist x z : NY (G x-G z) <= L * NY (x-z).
    have h := hL.2.2 x z Logic.I Logic.I.
    by rewrite !real_norm_metric_distanceE in h.
  have hBound := @norm_differential_global_lipschitz_bound R Y Y NY NY hNY hNY G y D L hD hDist b.
  rewrite (hAgree y D hD).
  have hUnit : NY b = 1.
    by rewrite euclidean_one_norm_coordinate /euclidean_one_embed ffunE normr1.
  by rewrite {1}euclidean_one_norm_coordinate hUnit mulr1 in hBound.
- by rewrite (hDefault y hy) normr0; exact: ltW hL.1.
Qed.
End SliceScalarDerivativeField.
