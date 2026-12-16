(** OpenAI (2026), Lemma 7.2. The two tests of height at a fixed radius. *)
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
From OpenAI2026aer Require Import FailureRadialGradient FailureRadialHeight
  FailureRadialFlux FailureRadialDisk FailureRadialNormal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialBundle.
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
Variables (Y0 : E -> E) (DY : E -> Hom E E).
Local Notation G0 := (@aer_horizontal_test R n m S DY).
Local Notation C := (26*k+4*k^+2).
Hypotheses (high : @is_euclidean_submanifold R n m 3 S)
  (curv : @aer_tensor_derivative_bound R n S k Xi)
  (field : is_norm_class_one_field N N setT Y0 DY)
  (tang : forall y, S y -> norm_tangent_cone N S y (Y0 y))
  (agree : forall y, S y -> Y0 y = tau y (y-c))
  (grad : forall y, S y -> N (y-c) <= r -> ON (G0 y-tau y) <= k^+2*r^+2)
  (normal : forall y, S y -> N (y-c) <= r -> N (y-c-tau y (y-c)) <= k*r*N (y-c))
  (r1 : r <= 1) (d1 : d <= 1) (meas : measure_measurable V (disk r)).

(** Source for [aer_failure_radial_bundle]: blueprint eq:ce:limitidentities.
    The flux in the normal test and in the height derivative is
    the same integral. The tilt used to bound the errors is taken
    over the closed disc. No positive lower bound for the height
    is needed here. *)
Theorem aer_failure_radial_bundle (H0 J0 D0 L0 U0 : R) :
  int (fun z => H z) H0 -> int (fun z => J z) J0 ->
  int (fun z => D z) D0 -> int (fun z => Lambda z) L0 -> raw r tilt U0 ->
  exists R0 F0 : R,
    [ /\ int (fun z => rad z) R0, int (fun z => flux z) F0,
      [ /\ 0 <= H0, 0 <= J0, 0 <= D0, 0 <= L0 & 0 <= R0 ],
      int (fun z => r^+2*(f z*w z)) L0 &
      [ /\ F0^+2 <= R0*H0, `|D0-F0| <= lc*L0 + 2*k*(d*r)*D0,
        D0 <= r^+2*U0, R0 <= 32*r^+2*U0 &
        J0-m%:R*H0 <= 2*F0 + m%:R*C*r*H0 +
          (6*k*d*r+(k*r)^+2)*J0 + 192*d^+2*r^+2*U0 ] ].
Proof.
move=> hi ji di li ui.
have [dn ln plain [F0 [fi small]]] := @aer_failure_radial_normal
  R n m U V S K k tube c F var Xi mn stationary proper ck ks tensor zero radial
  r d rp outside height D0 L0 di li.
have [Y [da estimate]] := @aer_failure_radial_gradient R n m U S k tube c F dp
  Xi setT Y0 tensor (fun _ _ => I) (fun y sy _ => @agree y sy) DY high curv field tang.
have geo x (ux : U x) (sx : measure_support mu x) (inside : t x < r^+2) :
    [ /\ N (disp x) <= d*r, ON (Y x-tau (P x)) <= C*r &
      N (chord x-W x) <= k*r*rho x ].
  have thin := height ux sx inside.
  have local0 : rho x <= r.
    by rewrite -(ler_sqr (inner_norm_nonnegative hB _) (ltW rp)); exact: ltW.
  have sy := aer_tube_range tube ux.
  have top := le_trans thin (ler_piMl (ltW rp) d1).
  split=> //.
  - exact (estimate x r (k^+2) ux (ltW rp) r1 (sqr_ge0 k) top inside
      (@grad _ sy local0)).
  exact (@normal _ sy local0).
have [cost [ci major]] := @aer_failure_radial_tilt R n m U V S k tube c var r
  rp meas U0 ui.
have [jn price] := @aer_failure_radial_height R n m U V S K k tube c F dp
  Y da var stationary proper ck ks 1 r d C ler01 rp radial outside geo
  cost major H0 F0 J0 U0 hi fi ji ci.
have [R0 [rn ri]] := @aer_failure_radial_energy R n m U V S K c F Y da
  var proper ck ks 1 r ler01 rp radial outside.
have [_ hn square _] := @aer_failure_radial_flux R n m U V S k tube c F dp var
  1 r ler01 R0 H0 F0 ri hi fi.
have [db rb] := @aer_failure_radial_tilt_upper R n m U V S k tube c F dp var
  1 r ler01 rp meas U0 D0 R0 ui di ri.
rewrite mul1r in db; rewrite mulr1 in rb; rewrite [192*1]mulr1 in price.
exists R0,F0.
split; [exact ri | exact fi | by split | exact plain |].
split; [exact square | exact small | exact db | exact rb | exact price].
Qed.
End FailureRadialBundle.
