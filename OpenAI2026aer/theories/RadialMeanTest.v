(** OpenAI (2026), Lemma 2.1(3), blueprint lt:monotonicity.
    The primitive in the squared radial coordinate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialArithmetic
  ContinuousMultilinearUP ContinuousMultilinearSealed ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth ScalarClassZeroMeasurable
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra RealMetricBackground NormMetric NormMetricScaleContinuity
  RealOpenIntervals NormDifferentialLocalMaximum ScalarCoefficients.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import InwardCalculus.

From Federer Require Import TensorUP ProductInnerDifferential NormBilinearDifferentialAlgebra Hom InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws NormDifferentialBilinearProduct
  NormDifferentialSubtraction NormDifferentialFiniteCalculus
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialScalarProduct
  NormDifferentialLocal
  NormBoundedLinearTopology MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import MeanCutoff MeanPrimitive RadiusSquare.
From Federer Require Import InnerNormTopologyAdapters.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialMeanTest.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation D := (@has_real_curve_derivative R).
Variable n : nat.
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation H := (Hom E R^o).
Variable p : X.
Local Notation j := (fun x : X => x-p).
Local Notation u := (fun x : X => N (j x)^+2).
Variable r : R.
Local Notation W := (metric_open_ball p r).
Local Notation A := (@real_open_interval R 0 1).
Hypothesis r0 : 0 < r.

(** Source for [aer_ball_interior]: blueprint lt:monotonicity,
    following eq:lt:mon:derivative. *)
Lemma aer_ball_interior x : W x -> norm_domain_interior N W x.
Proof.
move=> wx; apply/(norm_domain_interior_neighbourhood GN _ x).
exact (open_nbhs_nbhs (conj ((inner_norm_openP hB W).1 (metric_open_ball_open p r)) wx)).
Qed.

(** Source for [aer_ball_parameter]: blueprint lt:monotonicity,
    following eq:lt:mon:identity. The centre has parameter 1/4. *)
Definition aer_ball_parameter (x : E) := (4*r^+2)^-1 * u x + 1/4.

(** Source for [aer_ball_parameter_range]: blueprint lt:monotonicity,
    following eq:lt:mon:identity. *)
Lemma aer_ball_parameter_range x :
  W x -> 0 < aer_ball_parameter x <= 1/2.
Proof.
move=> wx.
have len : N (j x) < r by move: wx; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
have sq := lerXn2r 2 (inner_norm_nonnegative hB (j x)) (ltW r0) (ltW len).
have d0 : 0 < 4*r^+2 by rewrite mulr_gt0 ?ltr0n ?exprn_gt0.
have low : 0 <= (4*r^+2)^-1 * u x by apply: mulr_ge0; [rewrite invr_ge0 ltW|exact: sqr_ge0].
have high : (4*r^+2)^-1 * u x <= 1/4.
  rewrite mulrC ler_pdivrMr //.
  have -> : 1/4*(4*r^+2) = r^+2 by field.
  exact sq.
by rewrite /aer_ball_parameter; apply/andP; split; lra.
Qed.

(** Source for [aer_ball_parameter_differential]: blueprint
    lt:monotonicity, following eq:lt:mon:identity. *)
Lemma aer_ball_parameter_differential :
  norm_class_all_orders GN GA W aer_ball_parameter /\
  forall x, W x -> exists L : H,
    has_norm_differential N abs W aer_ball_parameter x L /\
    forall v, L v = 2*(4*r^+2)^-1*B (j x) v.
Proof.
have [cg [L [field rule]]] := @aer_radius_profile R n p _ _
  (allard_slice_smooth_affine (4*r^+2)^-1 (1/4)).
split.
- move=> k; exact (@norm_class_open_restriction R E R^o N abs GN GA setT W
    aer_ball_parameter k (fun _ _ => I) aer_ball_interior (cg k)).
move=> x wx; exists (L x); split; last exact: rule.
exact (@norm_differential_restrict R E R^o N abs setT W _ x (L x)
  (fun _ _ => I) (aer_ball_interior wx) (norm_class_one_differential field I)).
Qed.
Variables (a b : R) (f df : R -> R) (c : R).
Hypotheses (profile : aer_mean_cutoff a b f df) (c0 : 0 < c).
Local Notation t := aer_ball_parameter.

(** Source for [aer_mean_test_exists]: blueprint lt:monotonicity,
    following eq:lt:mon:identity. The gradient of this scalar
    test is the negative radial vector times the cutoff. *)
Theorem aer_mean_test_exists :
  exists (phi : E -> R) (L : E -> H),
    [ /\ norm_class_all_orders GN GA W phi,
      is_norm_class_one_field N abs W phi L,
      forall x, W x -> 0 <= phi x,
      forall x, W x -> b <= c*u x -> phi x = 0 &
      forall x, W x -> forall v, L x v = - f (c*u x)*B (j x) v ].
Proof.
have pos : 0 <= c*r^+2 by rewrite mulr_ge0 ?sqr_ge0 //; exact: ltW.
have [g [cg dg inc]] := @aer_mean_scalar_test R a b f df profile (c*r^+2) pos.
have [ct dt] := aer_ball_parameter_differential.
have into x (wx : W x) : A (t x).
  have /andP[low hi] := aer_ball_parameter_range wx; split=> //; lra.
have same x : c*r^+2*(4*t x-1) = c*u x.
  rewrite /aer_ball_parameter; field; by rewrite gt_eqF.
pose phi x := 2*r^+2*(g (1/2)-g (t x)).
have smooth : norm_class_all_orders GN GA W phi.
  move=> k.
  have smoothg := @norm_class_compose_on R E R^o R^o N abs abs GN GA GA
    W A t g k into (ct k) (cg k).
  have constant := @norm_class_constant R E R^o N abs GN GA W (g (1/2)) k aer_ball_interior.
  exact (@norm_class_scale R E R^o N abs GN GA W _ (2*r^+2) k
    (norm_class_subtract constant smoothg)).
have [L dl] := (@norm_class_firstP R E R^o N abs GN GA W phi).1 (smooth 1%N).
exists phi,L; split=> //.
- move=> x wx; apply: mulr_ge0; first by rewrite mulr_ge0 ?ler0n ?sqr_ge0.
  exact (inc _ (aer_ball_parameter_range wx)).1.
- move=> x wx high; have zero := (inc _ (aer_ball_parameter_range wx)).2.
  by rewrite /phi zero ?mulr0 // same.
move=> x wx v.
have [T [dT rule]] := dt _ wx.
have chain := @norm_differential_compose_on R E R^o R^o N abs abs GN GA GA
  W A t g x T _ into dT (dg _ (into _ wx)).
have dc := @norm_differential_constant R E R^o N abs GN GA W x (g (1/2))
  (aer_ball_interior wx).
have diff := norm_differential_scale GN GA (2*r^+2) (norm_differential_subtract GN GA dc chain).
rewrite (norm_differential_unique GN GA (norm_class_one_differential dl wx) diff)
  hom_scaleE (linB (hom_eval_linear _)) hom_zeroE hom_compE rule same.
change (2*r^+2*(0-(2*(4*r^+2)^-1*B (j x) v)*f (c*u x)) = - f (c*u x)*B (j x) v).
field; by rewrite gt_eqF.
Qed.
(** Source for [aer_mean_test_support]: blueprint lt:monotonicity,
    eq:lt:mon:cutoff. One compact set suffices at all smaller
    radii. *)
Lemma aer_mean_test_support (beta : R) :
  0 < beta < 1 -> 1 <= c*r^+2 ->
  [ /\ compact (metric_closed_ball p (beta*r)),
    metric_closed_ball p (beta*r) `<=` W &
    forall x, ~ metric_closed_ball p (beta*r) x -> beta^+2 <= c*u x ].
Proof.
move=> /andP[b0 b1] cr; split.
- exact: euclidean_closed_metric_ball_compact.
- move=> x hx; have br : beta*r < r by rewrite -[in ltRHS](mul1r r) ltr_pM2r.
  exact (le_lt_trans hx br).
move=> x out.
have len : beta*r <= N (j x).
  move: out; rewrite /metric_closed_ball /mkset metric_sym inner_metric_distanceE=> no.
  by apply: ltW; rewrite ltNge; apply/negP.
have sq := lerXn2r 2 (mulr_ge0 (ltW b0) (ltW r0)) (inner_norm_nonnegative hB _) len.
apply: (le_trans _ (ler_wpM2l (ltW c0) sq)).
have := ler_wpM2l (sqr_ge0 beta) cr; by rewrite mulr1 exprMn mulrCA.
Qed.
End RadialMeanTest.
