(** OpenAI (2026), Lemma 7.2. Normal test on a minimal graph. *)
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
From Federer Require Import MetricClosedBalls MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction PartialZeroExtension RestrictedIntegralIdentity.
From Allard Require Import AllardFiniteMeanCurvature.
From OpenAI2026aer Require Import ProjectionMass MeanField RelativeDerivative
  ReferenceWeight TubeJacobian IntegralCauchy NormalError NormalTest.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialNormal.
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
Variable V : set L -> \bar R.
Local Notation var0 := (@allard_local_total_first_variation R n m U V U = 0%E).
Local Notation int a b := (is_measure_integral V (real_total_integrand a) b%:E).
Local Notation mu := (@local_varifold_weight R n m U V).
Variables (S K : set X) (k : R).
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

Hypothesis var : allard_local_varifold V.
Local Notation base := (fun z : L => P (pos z)).
Local Notation disk s := (base @^-1` @metric_closed_ball R X c s).
Local Notation raw s f b :=
  (is_measure_integral (measure_restrict V (disk s)) (real_total_integrand f) b%:E).

Variable Xi : E -> Hom E (Hom E E).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB basis)).
Local Notation dn := (@aer_normal_derivative R n m S (fun _ => 0)).
Local Notation ref := (@aer_tube_weight R n m S U Xi (fun _ => 0) true).
Hypotheses (mn : (m <= n)%N)
  (stationary : var0) (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S)
  (tensor : @aer_reference_tensor R n m S Xi)
  (zero : forall y, S y -> aer_mean_field Xi y = 0)
  (radial : @aer_squared_radius R n U t rho v).
Variables (r d : R).
Hypotheses (rp : 0 < r)
  (outside : forall x, U x -> ~ K (P x) -> r^+2 <= t x)
  (height : forall x, U x -> measure_support mu x -> t x < r^+2 ->
    N (disp x) <= d*r).
Local Notation f z := (1*aer_phi 4 r (t (pos z))).
Local Notation g z := (1*aer_psi 4 r (t (pos z))).
Local Notation w := (fun z => (N (dz z))^+2).
Local Notation H z := (g z*w z).
Local Notation D z := (r^+2*(f z*tilt z)).
Local Notation Lambda z := (r^+2*(f z*ref z)).
Local Notation flux z := (g z*rho (pos z)*B (dz z) (T z (v (pos z)))).
Local Notation J z :=
  (1*(2*4)*aer_psi 3 r (t (pos z))*(t (pos z)/r^+2)*w z).
Local Notation b z := (aer_radial_defect (inc z).2 (v (pos z))).
Local Notation rad z := (g z*t (pos z)*b z).
Local Notation lc := (aer_trace_coefficient (m%:R:R) k).

(** Source for [aer_failure_radial_minimal]: blueprint eq:ce:limitidentities.
    The weight of the normal test reduces to the height squared
    because the mean curvature and its derivative vanish. *)
Lemma aer_failure_radial_minimal z : ref z = w z.
Proof.
have sy := @aer_tube_range R n m S U k tube (pos z) (set_valP z).
have nil : dn (base z) = 0.
  rewrite /aer_normal_derivative /=; apply: hom_ext=> v0.
  by rewrite (linB (hom_eval_linear _)) hom_compE !hom_zeroE (lin0 (hom_linear _)) subrr.
by rewrite /aer_tube_weight /aer_reference_weight (zero sy) nil
  inner_norm0 normr0 expr0n /= !addr0.
Qed.

(** Source for [aer_failure_radial_normal]: blueprint eq:ce:limitidentities.
    Keep the two geometric errors while identifying the
    flux appearing in the derivative of the height. *)
Theorem aer_failure_radial_normal (D0 L0 : R) :
  int (fun z => D z) D0 -> int (fun z => Lambda z) L0 ->
  [ /\ 0 <= D0, 0 <= L0, int (fun z => r^+2*(f z*w z)) L0 &
    exists F0 : R, int (fun z => flux z) F0 /\ `|D0-F0| <= lc*L0 + 2*k*(d*r)*D0 ].
Proof.
move=> di li.
have dp0 z : 0 <= f z :=
  mulr_ge0 ler01 (andP (aer_phi_bounds 4 r (sqr_ge0 (rho (pos z))))).1.
have mean := @aer_mean_field_value R n m S Xi mn surface tensor.
split.
- apply: (aer_real_integral_nonnegative var.1 di).
  apply: (measure_almost_everywhere_mono var.1 _
    (measure_almost_everywhere_true var.1))=> z _.
  exact (mulr_ge0 (sqr_ge0 _) (mulr_ge0 (dp0 z) (aer_tube_tilt_nonnegative tube z))).
- apply: (aer_real_integral_nonnegative var.1 li).
  apply: (measure_almost_everywhere_mono var.1 _
    (measure_almost_everywhere_true var.1))=> z _.
  exact (mulr_ge0 (sqr_ge0 _) (mulr_ge0 (dp0 z)
    (@aer_tube_weight_nonnegative R n m S U Xi (fun _ => 0) true z))).
- move: li; congr (is_measure_integral _ (real_total_integrand _) _).
  by apply: funext=> z; rewrite aer_failure_radial_minimal.
exact (@aer_normal_test_integral R n m U V S K k tube var stationary proper ck ks
  t rho v 4 r isT rp radial outside 1 d (aer_mean_field Xi)
  (fun y => `|(dn y : HN)|) ler01 height mean D0 L0 di li).
Qed.
End FailureRadialNormal.
