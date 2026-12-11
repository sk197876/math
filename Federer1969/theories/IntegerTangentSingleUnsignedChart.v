(** Federer (1969), 4.1.28, p. 386:
    condition (4) gives an original rectifiable
    current by integer source levels and mass
    limits. In positive degree the preceding
    exact gluing theorem then gives condition (3)
    with one unsigned compact source in R^m. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorNorm AssociatedSubspace SimpleElementary AlternatingPairing CurrentCoefficientNorms CurrentSpaces
  CurrentSupportGeometry SmoothCompactSet IntegralCurrentClassesUP
  RectifiableCurrentCharacterisationUP CurrentPartialDensityTotalRepresentative
  IntegerTangentCarriedField CurrentIntegerSimpleDensityRectifiable
  RectifiableSingleUnsignedChart PartialFunctionUP PartialFunctionExtensionUP
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureApproximateTangentUP
  HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section IntegerTangentSingleChart.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).
Local Notation V := (exterior_power X m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable T : @current_space R h2 n U hU m.
Hypothesis hCompact : @compact (real_norm_metric_space hNX)
  (@current_support R h2 n U hU m T).

(** Source for [integer_tangent_density_rectifiable]: the
    integer-level step in (4) implies (3),
    4.1.28, p. 386, first proves the
    original rectifiable property. It is valid
    in all degrees and derives every mass,
    representation and chart witness internally. *)
Theorem integer_tangent_density_rectifiable :
  @is_integer_tangent_density_current R h2 n m U hU T ->
  @is_rectifiable_current R h2 n U hU m T.
Proof.
move=> [B [hB [hRect [hSupport [eta [hLp [hAction hGeometry]]]]]]].
pose gamma := measure_restrict H B.
pose hGamma := measure_restrict_is_measure hH B.
pose Support := @current_support R h2 n U hU m T.
pose K := @Build_smooth_compact_set R X NX hNX U Support
  (fun x hx => hx.1) hCompact.
have [g [hExtension [hGLp hGAction]]] :=
  @current_partial_density_total_representative R h2 n m U hU gamma hGamma eta T hLp hAction.
have hGGeometry : measure_almost_everywhere_on H B [set x | exists q : nat,
    simple (g x) /\ (0<q)%N /\ EN (g x)=q%:R /\
      measure_approximate_tangent_cone hNX gamma m x=[set z | FedererSimple.T (g x) z]].
  apply: (measure_null_subset hH _ hGeometry)=> x [hBX hNot].
  split; first exact: hBX.
  move=> [v [q [hValue [hSimple [hQ [hLength hTangent]]]]]].
  apply: hNot; exists q.
  by rewrite (@hExtension x v hValue).
have [xi [hXi [hSource [hInteger hValues]]]] :=
  @integer_tangent_carried_field R h2 n m U hU K B hB hRect hSupport g hGLp T hGAction hGGeometry.
have [L hL] := @current_integer_simple_density_rectifiable R h2 n m U hU K xi T
  hXi hSource hInteger.
by exists L.
Qed.

(** Source for [integer_tangent_single_unsigned_chart]: the
    original implication (4) to (3) of
    4.1.28, p. 386, in positive degree.
    Every tolerance is a mass error and
    the source is exactly one unsigned R^m
    characteristic current. The positive-degree qualification
    is required for signed-chart gluing. *)
Theorem integer_tangent_single_unsigned_chart (hM : (0<m)%N) :
  @is_integer_tangent_density_current R h2 n m U hU T ->
  @is_single_chart_mass_approximable_current R h2 n m U hU T.
Proof.
move=> hInteger.
exact: (@rectifiable_current_single_unsigned_chart R h2 n m U hU hM T
  (integer_tangent_density_rectifiable hInteger)).
Qed.
End IntegerTangentSingleChart.
