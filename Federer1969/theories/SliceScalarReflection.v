(** Federer (1969), 4.3.4, p. 441: change the sign of the
    scalar function to apply the right-sided estimates of
    4.2.1 to the left slices. The strict thresholds give the
    exact reflection identity at every level. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealMetricBackground RealNormUP NormMetric
  NormMetricScaleContinuity NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentDomain CurrentSpaces
  CurrentBoundary CurrentIntegrationCriterion CurrentMeasurableRestriction
  CurrentMeasurableRestrictionWhole
  CurrentSlicesUP NormalCurrentsUP SmoothCompactSet FlatCurrentSpaces
  CurrentSliceFlatLength.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceScalarReflection.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n U).
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation bd := (@current_boundary R h2 n m U hU).
Variable u : X -> R.
Hypothesis hu : continuous (u : XT -> real_line_metric R).
Local Notation v := (fun x : X => -u x).

(** Source for [slice_scalar_reflected_continuous]: reflection preserves
    continuity for the change of side in 4.3.4, p. 441. *)
Lemma slice_scalar_reflected_continuous : continuous (v : XT -> real_line_metric R).
Proof.
pose neg : real_line_metric R -> real_line_metric R := fun t => -t.
have hNeg : continuous neg.
  apply: (@metric_fixed_lipschitz_continuous R _ _ _ 1 ler01)=> s t.
  have hDifference : -s-(-t) = -(s-t) by rewrite opprB opprK addrC.
  by rewrite /neg !real_line_metric_distanceE mul1r hDifference normrN.
change (continuous (neg \o (u : XT -> real_line_metric R))).
by move=> x; apply: continuous_comp; [exact: hu x|exact: hNeg (u x)].
Qed.

Variable T : C m.+1.
Hypothesis hT : @is_integration_representable_current R h2 n m.+1 U hU T.
Hypothesis hB : @is_integration_representable_current R h2 n m U hU (bd T).
Local Notation Plus r := (@current_slice_plus R h2 n m U hU u hu T hT hB r).
Local Notation Minus r := (@current_slice_minus R h2 n m U hU u hu T hT hB r).
Local Notation Rev r := (@current_slice_plus R h2 n m U hU v
  slice_scalar_reflected_continuous T hT hB r).

(** Source for [slice_scalar_minus_reflected_plus]: the reflected
    right slice equals the negative left slice, directly from the
    one-sided definitions of Federer 4.2.1, p. 395, for 4.3.4. *)
Lemma slice_scalar_minus_reflected_plus r : Minus r = - Rev (-r).
Proof.
have hEq : @current_slice_strict_superlevel R n U v (-r) =
    @current_slice_strict_sublevel R n U u r.
  apply/seteqP; split=> x; rewrite /current_slice_strict_superlevel
    /current_slice_strict_sublevel /=; move=> hx; lra.
have hRT := @current_measurable_restriction_set_congruence R h2 n m.+1 U hU T hT _ _
  (@current_slice_strict_superlevel_measurable R h2 n U hU v
    slice_scalar_reflected_continuous m.+1 T hT (-r))
  (@current_slice_strict_sublevel_measurable R h2 n U hU u hu m.+1 T hT r) hEq.
have hRB := @current_measurable_restriction_set_congruence R h2 n m U hU (bd T) hB _ _
  (@current_slice_strict_superlevel_measurable R h2 n U hU v
    slice_scalar_reflected_continuous m (bd T) hB (-r))
  (@current_slice_strict_sublevel_measurable R h2 n U hU u hu m (bd T) hB r) hEq.
by rewrite /current_slice_minus /current_slice_plus hRT hRB opprB.
Qed.
End SliceScalarReflection.

Section SliceScalarMeanLift.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation C d := (@current_space R h2 n U hU d).
Variable u : X -> R.
Hypothesis hu : continuous (u : XT -> real_line_metric R).
Local Notation v := (fun x : X => -u x).
Local Notation hv := (@slice_scalar_reflected_continuous R n u hu).
Variable T : C m.+1.
Hypothesis hN : @is_normal_current R h2 n U hU m.+1 T.
Variable K : smooth_compact_set hNX U.
Hypothesis hTK : @current_support R h2 n U hU m.+1 T `<=` smooth_compact_carrier K.
Local Notation hFN := (@flat_current_norm_is_norm R h2 n m U hU K).
Local Notation FM := (real_norm_metric_space hFN).
Local Notation inc := (@flat_current_inclusion R h2 n m U hU K).
Local Notation L r := (@current_slice_flat_lift R h2 n m U hU K u hu T hN hTK r).
Local Notation Lneg r := (@current_slice_flat_lift R h2 n m U hU K v hv T hN hTK r).
Local Notation Plus r := (@current_slice_plus R h2 n m U hU u hu T hN.1.1 hN.1.2 r).
Local Notation Minus r := (@current_slice_minus R h2 n m U hU u hu T hN.1.1 hN.1.2 r).

(** Source for [slice_scalar_mean_lift]: the average of the two flat
    slices in 4.3.4, p. 440, as an element of the original flat
    normed space with its fixed compact index. *)
Definition slice_scalar_mean_lift (r : R) : FM :=
  (2:R)^-1 *: (L r - Lneg (-r)).

(** Source for [slice_scalar_mean_lift_inclusion]: the included
    average is the arithmetic mean of the actual one-sided
    slices in Federer 4.3.4, p. 440. *)
Lemma slice_scalar_mean_lift_inclusion r :
  inc (slice_scalar_mean_lift r) = (2:R)^-1 *: (Plus r + Minus r).
Proof.
rewrite /slice_scalar_mean_lift (linZ (hom_linear inc)) (linB (hom_linear inc))
  !current_slice_flat_lift_inclusion.
by rewrite (@slice_scalar_minus_reflected_plus R h2 n m U hU u hu T hN.1.1 hN.1.2 r).
Qed.
End SliceScalarMeanLift.
