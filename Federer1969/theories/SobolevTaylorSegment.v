(** Federer (1969), 5.2.4, p. 538, the scalar majorant on the
    segment from a point in the ball to its centre. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module.
From Federer Require Import InnerProductUP InnerMetric InnerNorm InnerNormedTopology
  RealMetricBackground RealNormUP NormMetric AffineDilation TopologicalProductMaps
  StieltjesSubstitution SegmentRetractionTopology CurveVariationUP CurveArcLength
  StieltjesIntegral StieltjesMonotone NormedStieltjesUP NormedStieltjesLaws
  NormedStieltjesLocal LebesgueScalarMeasure EuclideanLebesgueBoxes
  LebesgueContinuousDegenerateIntegral LebesgueCharacteristicQuotients MeasureUP MeasureRestriction
  RestrictedIntegralIdentity MeasureIntegralUP
  SummableRealFunctionUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialZeroExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [sobolev_affine_segment_in_ball]: the Taylor segment in
    Federer 5.2.4, p. 538, stays in the original open ball. The distance
    to the centre is multiplied by one minus the segment parameter. *)
Lemma sobolev_affine_segment_in_ball (R : realType) (X : lmodType R)
    (B : X -> X -> R) (hB : is_inner_product B)
    (x b : X) (r t : R) :
  0 <= t <= 1 -> inner_norm hB (x-b) < r ->
  inner_norm hB (@affine_dilation R X b (1-t) x-b) < r.
Proof.
move=> /andP [ht0 ht1] hx.
have hs0 : 0 <= 1-t by rewrite subr_ge0.
have hs1 : 1-t <= 1 by rewrite lerBlDr lerDl.
have hSub : @affine_dilation R X b (1-t) x-b = (1-t)*:(x-b).
  rewrite /affine_dilation scalerBl scale1r scalerBr -!addrA.
  by rewrite [b + (- ((1-t)*:b) + _)]addrCA [b + ((1-t)*:x + -b)]addrCA subrr addr0 addrC.
rewrite hSub inner_normZ (ger0_norm hs0).
have hMul := ler_wpM2r (inner_norm_nonnegative hB (x-b)) hs1.
rewrite mul1r in hMul.
exact: le_lt_trans hMul hx.
Qed.

(** Source for [sobolev_affine_segment_direction]: Federer 5.2.4,
    p. 538, the equivalent two affine expressions of the point
    where the highest differential is evaluated. *)
Lemma sobolev_affine_segment_direction (R : realType) (X : lmodType R) (b x : X) (t : R) :
  @affine_dilation R X b (1-t) x = x+t*:(b-x).
Proof.
rewrite /affine_dilation subKr scalerBl scale1r scalerBr.
exact: addrCA.
Qed.

(** Source for [sobolev_affine_segment_continuous]: the affine segment
    evaluation in the remainder integral of Federer 5.2.4, p. 538,
    is jointly continuous in its initial point and parameter. *)
Lemma sobolev_affine_segment_continuous (R : realType) (X : lmodType R)
    (B : X -> X -> R) (hB : is_inner_product B)
    (b : inner_metric_space hB) :
  continuous (fun p : inner_metric_space hB * real_line_metric R =>
    (@affine_dilation R X b (1-p.2) p.1 : inner_metric_space hB)).
Proof.
have hEq : (fun p : inner_metric_space hB * real_line_metric R =>
      (@affine_dilation R X b (1-p.2) p.1 : inner_metric_space hB)) =
    (fun p : inner_metric_space hB * real_line_metric R =>
      (p.2 *: b + (1-p.2) *: p.1 : inner_metric_space hB)).
  by apply: funext=> p; rewrite /affine_dilation subKr.
rewrite hEq=>p.
have h1 : continuous (fun p : inner_metric_space hB * real_line_metric R => p.1) :=
  @first_projection_continuous (inner_metric_space hB) (real_line_metric R).
have h2 : continuous (fun p : inner_metric_space hB * real_line_metric R => p.2) :=
  @second_projection_continuous (inner_metric_space hB) (real_line_metric R).
pose V := [the normedModType R of inner_metric_space hB].
pose S := [the topologicalType of (inner_metric_space hB * real_line_metric R)%type].
apply: (@continuousD R V S (fun q : S => q.2 *: b) (fun q : S => (1-q.2) *: q.1) p).
- apply: (@continuousZ R V S snd (fun _ => b) p); first exact: h2 p.
  exact: cst_continuous.
- apply: (@continuousZ R V S (fun q : S => 1-q.2) fst p); last exact: h1 p.
  apply: (@continuousB R R^o S (fun _ => 1) snd p); first exact: cst_continuous.
  exact: h2 p.
Qed.

(** Source for [sobolev_continuous_segment_scalar_integral]: the scalar
    integration along a Taylor segment in Federer 5.2.4, p. 538.
    The Lebesgue and Stieltjes versions coincide for the same continuous
    scalar majorant and identity integrator. *)
Lemma sobolev_continuous_segment_scalar_integral (R : realType)
    (g : real_line_metric R -> real_line_metric R) :
  continuous g ->
  let B := (`[0,1] : set (real_line_metric R)) in
  let nu := measure_restrict (@lebesgue_scalar_measure R) B in
  exists c, has_normed_stieltjes_integral (fun t : R^o => `|t|) g id 0 1 c /\
    is_measure_integral nu (real_total_integrand g) c%:E.
Proof.
move=> hg B nu.
have hId : curve_locally_finite_variation ((fun x : R => x) : R -> real_line_metric R).
  apply: monotone_locally_finite_variation; by move=> x y h.
have hSt := @normed_stieltjes_scalar_agreement R g id 0 1 hId hg ler01.
have hLeb := @lebesgue_continuous_segment_integral_including_diagonal R g 0 1 hg ler01.
have hB := @lebesgue_closed_test_interval_measurable R 0 1.
exists (stieltjes_integral id g 0 1); split=> //.
exact: (restricted_integral_zero_extension_iff (lebesgue_scalar_is_measure R)
  (real_total_integrand g) _ hB).2 hLeb.
Qed.
