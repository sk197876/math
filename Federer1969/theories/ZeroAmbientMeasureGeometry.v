(** Zero-degree extension checks for Federer (1969),
    4.1.28(5), p. 385. In the
    actual one-point R^0, every positive-radius
    ball is the whole space. The
    existing degree-zero density quotient and
    tangent definition can therefore be evaluated
    exactly. The printed 3.2.16 definition
    itself is stated for positive degree. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import HilbertFormCompactness ModuleQuotient
  RealNormUP NormMetric InnerNorm InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct ZeroDimensionalCoefficients
  ExteriorGrading ExteriorPowers SimpleZeroDegree AssociatedSubspace CurrentDiracDensity
  PartialFunctionUP MeasureRestriction MetricClosedBalls MetricDensities
  PositiveRadiusLimits PositiveRadiusLimitCongruence MeasureApproximateTangentUP
  TangentConeUP TangentConeBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section ZeroAmbientGeometry.
Variable R : realType.
Local Notation X := (R_n R 0%N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 0%N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R 0%N)).
Local Notation XT := (real_norm_metric_space hNX).
Variable gamma : set X -> \bar R.
Variable c : R.
Hypothesis hTotal : gamma setT=c%:E.

(** Source for [zero_ambient_metric_density_total]:
    the actual metric degree-zero density
    on R^0 is its total mass,
    supporting the normalized-density boundary test.
    Degree-zero comparison with Federer 4.1.28(5), p. 385. *)
Lemma zero_ambient_metric_density_total (x : X) :
  partial_function_graph (@metric_density R XT 0%N gamma) x c%:E.
Proof.
have hBall r : 0<r -> @metric_closed_ball R XT x r=setT.
  move=> hR; apply/seteqP; split=> y _; first exact: Logic.I.
  have hEqual : y=x := eq_trans (zero_coordinate_vector y) (esym (zero_coordinate_vector x)).
  have hDistance : @mdist R XT x y=0 :=
    eq_trans (congr1 (@mdist R XT x) hEqual) (mdistxx (x : XT)).
  change (is_true (@mdist R XT x y <= r)).
  by rewrite hDistance; exact: ltW hR.
have hValue r : 0<r -> @metric_ball_density R XT 0%N gamma x r=c%:E.
  by move=> hR; rewrite metric_ball_density_zero_degree (hBall r hR) hTotal.
have [hUpper hLower] := @positive_radius_limits_congr R
  (@metric_ball_density R XT 0%N gamma x) (fun _ => c%:E) hValue.
split.
- by rewrite /upper_metric_density hUpper (@positive_radius_limits_constant R c%:E).1.
- by rewrite /lower_metric_density hLower (@positive_radius_limits_constant R c%:E).2.
Qed.

(** Source for [zero_ambient_positive_measure_tangent]:
    the project's zero-degree tangent extension
    of a positive measure on R^0
    is exactly the associated subspace of
    the literal exterior unit. No positive-degree
    theorem is silently asserted at zero.
    Degree-zero comparison with Federer 4.1.28(5), p. 385. *)
Lemma zero_ambient_positive_measure_tangent (x : X) :
  0<c -> measure_approximate_tangent_cone hNX gamma 0%N x=
    [set z | FedererSimple.T (@current_scalar_multivector_unit R 0%N) z].
Proof.
move=> hC; rewrite (zero_coordinate_vector x).
apply: funext=> v; apply: propext; split.
- move=> _; apply: (@scalar_associated_zero R X 1 (oner_neq0 R) v).2.
  exact: zero_coordinate_vector.
- move=> _ S hZero.
  have hS : S 0.
    apply: contrapT=> hNot.
    have hEmpty : S=set0.
      apply/seteqP; split=> y; last by case.
      rewrite (zero_coordinate_vector y)=> hY; exact: False_ind _ (hNot hY).
    have hRestricted : measure_restrict gamma (~` S)=gamma.
      rewrite hEmpty; apply: funext=> A; by rewrite /measure_restrict setC0 setTI.
    rewrite hRestricted in hZero.
    have hConflict : 0%E=c%:E := partial_function_single_valued hZero
      (zero_ambient_metric_density_total (0:X)).
    have hNonzero : (c%:E : \bar R)!=0 by rewrite eqe; exact: lt0r_neq0 hC.
    by rewrite -hConflict eqxx in hNonzero.
  rewrite (zero_coordinate_vector v).
  apply: (@norm_tangent_zero_closure R X NX hNX S 0).2.
  exact: subset_closure hS.
Qed.
End ZeroAmbientGeometry.
