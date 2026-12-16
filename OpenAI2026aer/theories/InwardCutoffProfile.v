(** OpenAI (2026), Lemma 8.1. The cutoff at the inner edge of the collar. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLocal ProductInnerDifferential NormBoundedLinearTopology
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormClassZeroWhole EuclideanDistributionMeasureContext NormPowerScalar
  NormClassOneDirectionalField CoordinateClassSuccessor NormPartialDerivative
  RealMetricBackground RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives NormDifferentialLocalMaximum
  ScalarClassZeroMeasurable CompactMaximum NormHigherCurveDerivativeUP ScalarCoefficients.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import BundleCut MeanCutoff RadialWeights InwardCollarDepth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCutoffProfile.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation depth := (@aer_inward_depth R).


(** Source for [aer_inward_profile]: blueprint in:collar.
    The same smooth function is used for the partition of
    the weight and the truncation of the vector field. *)
Record aer_inward_profile (f df : R -> R) (M : R) : Prop := {
  aer_inward_profile_cut : aer_mean_cutoff 2 3 f df;
  aer_inward_profile_constant : 1 <= M;
  aer_inward_profile_bound : forall t, `|df t| <= M;
  aer_inward_profile_inner : forall t, t <= 2 -> df t = 0
}.

(** Source for [aer_inward_smooth_field]: blueprint eq:in:radialfield.
    Use the prescribed differential rather than a new choice of it. *)
Lemma aer_inward_smooth_field (f df : R -> R) :
  allard_slice_smooth f df ->
  is_norm_class_one_field abs abs setT f (fun t => coef (df t)).
Proof.
move=> [smooth der].
have [L dl] := (@norm_class_firstP R R^o R^o abs abs GA GA setT f).1 (smooth 1%N).
have eqn : (fun t => coef (df t)) = L.
  apply: funext=> t.
  exact (norm_differential_unique GA GA (der t) (norm_class_one_differential dl I)).
by rewrite eqn.
Qed.

(** Source for [aer_inward_profile_exists]: blueprint in:collar.
    The derivative vanishes on the plateau and is bounded on
    the compact transition interval. *)
Theorem aer_inward_profile_exists : exists f df M, aer_inward_profile f df M.
Proof.
have [f [df cut]] := @aer_mean_cutoff_exists R 2 3 (ltac:(by lra)).
have sf := aer_mean_profile cut.
have inner t (lo : t <= 2) : df t = 0.
  have peak : exists r : R, 0 < r /\ forall h, `|h| < r -> f (t+h) <= f t.
    exists 1; split; first exact: ltr01.
    move=> h _; rewrite (aer_mean_inner cut lo).
    exact (andP (aer_mean_range cut _)).2.
  have val := @norm_differential_local_maximum_zero R R^o abs GA setT f t
    (coef (df t)) (sf.2 t) peak 1.
  change (1 * df t = 0) in val; by rewrite mul1r in val.
have dd := aer_inward_smooth_field sf.
have near := @norm_class_one_directional_continuous R R^o R^o abs abs GA GA
  setT f _ 1 dd.
have eqn : (fun x => coef (df x) 1) = df.
  apply: funext=> x; change (1 * df x = df x); by rewrite mul1r.
rewrite eqn in near.
have cd := @scalar_class_zero_continuous R df near.
have neg : continuous (fun t : line => (-df t : R^o)).
  move=> t; exact (@continuousN R R^o line df t (cd t)).
have ne : ([set t : line | 2 <= t <= 3] !=set0).
  exists 2; rewrite /= lexx /=; lra.
have [y [_ high]] := continuous_compact_maximum ne (@segment_compact R 2 3) neg.
pose M := Num.max 1 (-df y).
have mp : 1 <= M by rewrite /M le_max lexx.
have mn := le_trans ler01 mp.
exists f,df,M; constructor=> // t.
case: (leP t 2)=> lo; first by rewrite (inner t lo) normr0.
case: (leP 3 t)=> hi; first by rewrite (aer_mean_outer cut hi).2 normr0.
rewrite (ler0_norm (aer_mean_decrease cut t)).
apply: (le_trans (high t (andb_true_intro (conj (ltW lo) (ltW hi))))).
by rewrite /M le_max lexx orbT.
Qed.

Variables (f df : R -> R) (M : R).
Hypothesis profile : aer_inward_profile f df M.
Local Notation mask r h := (aer_inward_cut r h f).

(** Source for [aer_inward_cut_rate]: blueprint eq:in:radialfield.
    Differentiate in squared distance with the radius fixed. *)
Definition aer_inward_cut_rate (r h s : R) :=
  df (depth r s/h) * (-((r^+2)^-1)/h).

(** Source for [aer_inward_cut_smooth]: blueprint eq:in:radialfield.
    The change in the scalar argument of the profile is affine. *)
Lemma aer_inward_cut_smooth (r h : R) :
  allard_slice_smooth (mask r h) (aer_inward_cut_rate r h).
Proof.
pose a := -((r^+2)^-1)/h.
have eqn : (fun s : R => a*s+h^-1) = (fun s => depth r s/h).
  apply: funext=> s; rewrite /a /aer_inward_depth; ring.
have aff := allard_slice_smooth_affine a h^-1.
rewrite eqn in aff.
exact (allard_slice_smooth_comp aff (aer_mean_profile (aer_inward_profile_cut profile))).
Qed.

(** Source for [aer_inward_cut_rate_bound]: blueprint eq:in:radialfield.
    The derivative loss is exactly one reciprocal depth factor. *)
Lemma aer_inward_cut_rate_bound (r h s : R) :
  0 < h -> `|aer_inward_cut_rate r h s| <= M*((r^+2)^-1/h).
Proof.
move=> hp.
have bn : 0 <= (r^+2)^-1/h by rewrite divr_ge0 ?invr_ge0 ?sqr_ge0 ?ltW.
rewrite /aer_inward_cut_rate normrM mulNr normrN (ger0_norm bn).
exact (ler_wpM2r bn (aer_inward_profile_bound profile _)).
Qed.

(** Source for [aer_inward_cut_transition]: blueprint eq:in:thinmass.
    On the support of the new divergence term the bulk weight
    agrees with the full weight. *)
Lemma aer_inward_cut_transition (p : nat) (r h s : R) :
  0 < h -> 8*h <= 1 -> aer_inward_cut_rate r h s <> 0 ->
  [ /\ h <= depth r s, depth r s <= 4*h & aer_inward_bulk p r h f s = aer_phi p r s ].
Proof.
move=> hp small ne.
have nz : df (depth r s/h) <> 0.
  by move=> zero; apply: ne; rewrite /aer_inward_cut_rate zero mul0r.
have lo : 2 < depth r s/h.
  rewrite ltNge; apply/negP=> low; exact (nz (aer_inward_profile_inner profile low)).
have hi : depth r s/h < 3.
  rewrite ltNge; apply/negP=> high.
  exact (nz (aer_mean_outer (aer_inward_profile_cut profile) high).2).
rewrite ltr_pdivlMr // in lo; rewrite ltr_pdivrMr // in hi.
have thin : 3 <= depth r s/h^+2.
  rewrite ler_pdivlMr ?exprn_gt0 // expr2; nra.
split; [lra | lra |].
by rewrite /aer_inward_bulk /aer_inward_thin
  (aer_mean_outer (aer_inward_profile_cut profile) thin).1 mul0r subr0.
Qed.
End InwardCutoffProfile.
