(** OpenAI (2026), Lemma 7.2. The lift of the projected chord. *)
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
From OpenAI2026aer Require Import TiltSpectrum FailureRadialShape FailureRadialGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialLift.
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
Local Notation lift := (@aer_lift R n S Xi Y0).
Local Notation j := (@aer_lift R n S Xi u).
Variable x : X.
Hypothesis ux : U x.
Local Notation y := (P x).
Local Notation sy := (aer_tube_range tube ux).
Local Notation Q := (@aer_tangent_plane R n m S y surface sy).
Local Notation lb := (@aer_lift_shape_value R n U m S k tube Xi tensor x ux).

(** Source for [aer_failure_radial_lift]: blueprint eq:ce:limitidentities.
    The radial contribution to the horizontal test contains
    the length of the projected chord. *)
Theorem aer_failure_radial_lift (T0 : G) :
  rho x * B (lift x) (set_val T0 (v x)) =
    (N (Y0 y))^+2 - t x*aer_tilt_form T0 (v x) (j x).
Proof.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S y surface sy.
have [A [M [toS fixed sym pair [_ small inv inv' formula]]]] :=
  @aer_nearest_differential R n m S U k tube x ux (F x)
    (norm_class_one_differential dp ux) b form.
have tangent := (@aer_failure_radial_unit R n m U S k tube c y sy).1.
have same := @aer_failure_radial_centre R n m S c W0 Y0 agree y sy (into ux).
have lift0 : lift x = rho x *: j x.
  by rewrite (lb Y0 form pair) (lb u form pair)
    same (linZ (hom_linear (Id-A))).
rewrite lift0 (inner_scalel hB) (inner_symmetric hB (j x)) aer_tilt_formE.
have [_ _ eqn] := @aer_radial_horizontal R n m A M inv inv' Q toS fixed sym _ tangent.
rewrite formula hom_compE tangent (lb u form pair) eqn same inner_normZ
  exprMn -normrX (ger0_norm (sqr_ge0 _)).
by ring.
Qed.

(** Source for [aer_failure_radial_stress]: blueprint eq:ce:limitidentities.
    The tilt in the error is bounded by the dimension of
    the tangent plane. *)
Theorem aer_failure_radial_stress (T0 : G) :
  (aer_tilt_form T0 (v x) (j x)-aer_radial_defect T0 (v x))^+2 <=
    aer_radial_defect T0 (v x) * ((3*k)^+2 * m%:R * (N (disp x))^+2).
Proof.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S y surface sy.
have [A [M [toS fixed sym pair [curvature small inv inv' formula]]]] :=
  @aer_nearest_differential R n m S U k tube x ux (F x)
    (norm_class_one_differential dp ux) b form.
have [tangent unit] := @aer_failure_radial_unit R n m U S k tube c y sy.
have diff := @aer_failure_radial_difference R n m A M small inv inv' Q toS fixed sym T0 _
  tangent unit.
rewrite formula hom_compE tangent (lb u form pair).
apply: (le_trans diff).
apply: (ler_wpM2l (andP (aer_radial_defect_bounds T0 _)).1).
have [/andP[_ ck] _] := aer_tube_form_norm tube ux form.
have upper := le_trans curvature (ler_wpM2r (inner_norm_nonnegative hB _) ck).
have a0 : 0 <= ON A := hom_operator_norm_nonnegative _ _ _ _.
have sq := lerXn2r 2 a0 (le_trans a0 upper) upper.
have /andP[lo hi] := (aer_tilt_trace_square Q T0).1.
rewrite exprMn.
apply: (le_trans (ler_pM lo (mulr_ge0 (sqr_ge0 _) (sqr_ge0 _)) hi
  (ler_wpM2l (sqr_ge0 3) sq))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End FailureRadialLift.
