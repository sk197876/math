(** Federer (1969), 5.2.3, pp. 536–537: the homogeneous
    bound at both radii, with finite inner norm and possibly
    infinite outer norm. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom InnerProductUP InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  NormMetric NormRegularity EuclideanNormClosedBalls MetricClosedBalls CoveringFamilyUP
  CurrentMapDifferential SymmetricForms SymmetricOperatorNorm
  EuclideanLebesgueDimensions MeasureRestriction PartialFunctionBasic
  EllipticL2 EllipticSystemForms EllipticTestGradient EllipticLocalMeasurability
  EllipticCompactL2Norm ConstantEllipticHarmonic EllipticHomogeneousBallNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HomogeneousExtendedBound.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Variable A : S_m H R^o 2.
Variables c M : R.
Variable f : X -> Y.
Variable b : T.
Variables r rho : R.
Local Notation Br := (metric_open_ball b r).
Local Notation BR := (metric_open_ball b rho).
Local Notation Df := (@current_map_differential R m k U f).
Local Notation DF := (fun x : T => (Df x : inner_metric_space hH)).
Local Notation F := (fun x : T => (f x : inner_metric_space hY)).
Local Notation normD := (elliptic_ball_l2_norm b r (partial_function_total DF)).
Local Notation normF := (elliptic_ball_l2_norm b rho (partial_function_total F)).

(** Source for [elliptic_homogeneous_extended_l2_estimate]:
    the homogeneous specialization of the local bound in
    Federer 5.2.3, p. 537, in the form needed in 5.2.5, p. 538.
    The finite inner norm follows from regularity and compactness. *)
Theorem elliptic_homogeneous_extended_l2_estimate :
  c <= M ->
  (symmetric_operator_norm GH.1 (fun a : R^o => (`|a|)%R) A <= M%:E)%E ->
  is_strong_ellipticity_bound A c -> is_constant_elliptic_harmonic U A f ->
  0 < r -> r < rho -> BR `<=` [set x : T | U x] ->
  (normD < +oo)%E /\
  ((Num.sqrt c)%:E * normD <= (Num.sqrt M / (rho-r))%:E * normF)%E.
Proof.
move=> hcM hM hStrong hHarm hr hGap hBR.
have hM0 : 0 < M := lt_le_trans hStrong.1 hcM.
pose K := @metric_closed_ball R NT b r.
have hK : @compact NT K := @euclidean_norm_closed_ball_compact R m b r.
have hBr (s : R) : metric_open_ball b s = [set x : T | NX (x-b) < s].
  apply: funext=> x; apply: propext.
  change ((mdist b x < s) <-> (NX (x-b) < s)).
  by rewrite inner_metric_distanceE -opprB inner_normN.
have hKU : K `<=` U.
  move=> x hx; apply: (@hBR x).
  rewrite hBr.
  rewrite /K euclidean_norm_closed_ballE in hx.
  exact: le_lt_trans hx hGap.
have hBK : Br `<=` K.
  move=> x hx; rewrite /K euclidean_norm_closed_ballE.
  rewrite hBr in hx; exact: ltW hx.
have hGrad := elliptic_gradient_hilbert_continuous (hHarm.1 1%N).
have [a ha] := @elliptic_continuous_field_compact_l2_finite R m H
  (@euclidean_hom_inner_product R m k) hH U K Br Df hK hKU hBK hGrad.
change (normD = a%:E) in ha.
split; first by rewrite ha ltry.
have hMeasF := @elliptic_restricted_continuous_field_measurable R m Y
  (@euclidean_inner_product R k) hY U BR f hBR (norm_class_continuous (hHarm.1 0%N)).
have hF0 := elliptic_l2_norm_nonnegative
  (measure_restrict_is_measure (euclidean_lebesgue_is_measure R m) BR) hMeasF.
change (is_true (0 <= normF)%E) in hF0.
case hF : normF => [p | |].
- rewrite ha -!EFinM lee_fin.
  have h := @elliptic_homogeneous_ball_l2_estimate R m k U A c M f b r rho a p
    (ltW hM0) hM hStrong hHarm hr hGap hBR ha hF.
  have hReorder : Num.sqrt M * p / (rho-r) = (Num.sqrt M / (rho-r)) * p by ring.
  by rewrite hReorder in h.
- have hCoeff : (0 < (Num.sqrt M / (rho-r))%:E)%E.
    rewrite lte_fin; apply: divr_gt0; last by rewrite subr_gt0.
    by rewrite sqrtr_gt0.
  by rewrite (gt0_muley hCoeff) leey.
- by move: hF0; rewrite ?hF.
Qed.
End HomogeneousExtendedBound.
