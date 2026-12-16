(** OpenAI (2026), Lemma 7.2. The half gradient of the squared chord. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerProductUP InnerProductLaws InnerNorm HomInner
  EuclideanHomOperator FiniteCoordinates TangentConeUP NormalConeUP
  EuclideanSubmanifoldUP InnerMetric InnerNormInequalities MetricSubsetBackground
  InnerNormedTopology RealMetricBackground MeasureUP MeasureBasic MeasureSupport
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP
  SummableRealArithmetic MeasurePushforward HausdorffMeasure HomSpaceTopology.
From Allard Require Import AllardFiniteSecondFundamentalForm
  AllardFiniteTangentProjector AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalFirstVariation AllardProjectionContinuity AllardImageVarifoldMaps.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube NearestDifferential
  ShapeTrace TiltBlock RadialWeights TubeTilt RadialField RadialProjection ShapeBound
  ProjectedRadius HeightVectorBounds.
From Federer Require Import NormRegularityOperations.
From OpenAI2026aer Require Import TangentTensor ShapeTrace LiftField LiftNormal
  LiftCurvature VariationContinuity ShapeInverse ShapeTube RadialShape
  RadialInverse RadialComparison RadialLift.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialGradient.
Variable R : realType.
Variables n m : nat.
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation basis := (@coordinate_basisP R n).
Local Notation IP := (hom_inner hB hB basis).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Variables (S : set X) (k : R).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation disp := (fun x : X => x-P x).
Local Notation dz := (fun z : L => disp (pos z)).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Local Notation surface := (aer_tube_manifold tube).
Local Notation tilt := (aer_tube_tilt tube).
Variables (c : X) (F : E -> Hom E E).
Local Notation chord := (fun x : X => P x-c).
Local Notation rho := (fun x : X => N (chord x)).
Local Notation t := (fun x : X => (rho x)^+2).
Local Notation u := (fun y : X => (N (y-c))^-1 *: tau y (y-c)).
Local Notation v := (fun x : X => F x (u (P x))).
Local Notation Z := (fun x : X => rho x *: v x).
Local Notation W := (fun x : X => tau (P x) (chord x)).
Hypothesis dp : is_norm_class_one_field N N U P F.
Local Notation GN := (inner_norm_real_norm hB).
Local Notation G := (projection_grassmann R n m).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation J := (Hom E (Hom E E)).
Variables (Xi : E -> J) (W0 : set X) (Y0 : E -> E).
Hypotheses (tensor : @aer_reference_tensor R n m S Xi)
  (into : forall x, U x -> W0 (P x))
  (agree : forall y, S y -> W0 y -> Y0 y = tau y (y-c)).

(** Source for [aer_failure_radial_centre]: blueprint eq:ce:limitidentities.
    The tangential projection of the chord is the product of
    its length and its projected direction, including at the
    centre. *)
Lemma aer_failure_radial_centre y :
  S y -> W0 y -> Y0 y = N (y-c) *: u y.
Proof.
move=> sy wy; rewrite (agree sy wy) scalerA.
case: (eqVneq (y-c) 0)=> [eqn|ne].
- by rewrite eqn (lin0 (hom_linear _)) scaler0.
have nz : N (y-c) != 0 by rewrite inner_norm_eq0.
by rewrite mulfV // scale1r.
Qed.

(** Source for [aer_failure_radial_unit]: blueprint eq:ce:limitidentities.
    The projected chord need only have length at most one. *)
Lemma aer_failure_radial_unit y :
  S y -> tau y (u y) = u y /\ N (u y) <= 1.
Proof.
move=> sy; pose Q := aer_tangent_plane surface sy.
split.
- rewrite (linZ (hom_linear _)); congr (_ *: _).
  exact: (orthogonal_projector_idempotent (projection_grassmannP Q)).
have hp : 0 <= (N (y-c))^-1 by rewrite invr_ge0; exact: inner_norm_nonnegative.
rewrite inner_normZ (ger0_norm hp).
case: (eqVneq (y-c) 0)=> [eqn|ne].
- by rewrite eqn inner_norm0 invr0 mul0r ler01.
have nz : 0 < N (y-c) by rewrite inner_norm_gt0.
rewrite mulrC ler_pdivrMr // mul1r.
exact: (aer_projected_length Q).
Qed.

Variable DY : E -> Hom E E.
Hypotheses (high : @is_euclidean_submanifold R n m 3 S)
  (curv : @aer_tensor_derivative_bound R n S k Xi)
  (field : is_norm_class_one_field N N setT Y0 DY)
  (tang : forall y, S y -> Tan y (Y0 y)).
Local Notation G0 := (@aer_horizontal_test R n m S DY).
Local Notation V := (fun x : X => F x (Y0 (P x))).

(** Source for [aer_failure_radial_gradient]: blueprint eq:ce:limitidentities.
    Differentiate after applying the nearest point differential.
    This gives the class one field even on the central fibre. *)
Theorem aer_failure_radial_gradient :
  exists Y : E -> Hom E E, is_norm_class_one_field N N U Z Y /\
    forall x r Q, U x -> 0 <= r -> r <= 1 -> 0 <= Q ->
      N (disp x) <= r -> t x < r^+2 ->
      ON (G0 (P x)-tau (P x)) <= Q*r^+2 ->
      ON (Y x-tau (P x)) <= (26*k+4*Q)*r.
Proof.
have [Y dy] := aer_inverse_radial_class tube tensor dp high field tang.
have same x (ux : U x) : V x = Z x.
  by rewrite (aer_failure_radial_centre (aer_tube_range tube ux) (into ux))
    (linZ (hom_linear (F x))).
exists Y; split.
- have cv := (@norm_class_firstP R E E N N GN GN U V).2 (ex_intro _ _ dy).
  have ca := @norm_class_domain_agreement R E E N N GN GN U V Z 1 same cv.
  split; [exact: (norm_class_continuous ca)| | exact: (norm_class_one_continuity dy)].
  move=> x ux.
  exact: (norm_differential_domain_agreement GN same (norm_class_one_differential dy ux)).
move=> x r Q ux rp r1 qp zr inside grad.
have sy := aer_tube_range tube ux.
have base : N (Y0 (P x)) <= r.
  rewrite (agree sy (into ux)).
  apply: (le_trans (aer_projected_length (aer_tangent_plane surface sy) (chord x))).
  by rewrite -(ler_sqr (inner_norm_nonnegative hB _) rp); exact: ltW.
exact: (aer_half_gradient_derivative tube tensor dp high curv field tang ux dy
  rp r1 qp zr base grad).
Qed.
End FailureRadialGradient.
