(** OpenAI (2026), Lemma 7.2. The annular moment of the height. *)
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
From Federer Require Import RadonSupport MeasureAlmostUP MeasureAlmostBasic.
From OpenAI2026aer Require Import ProjectionMass IntegralCauchy
  TubeRadialIntegral HeightProduct HeightDerivative.
From OpenAI2026aer Require Import FailureRadialHeightCost
  FailureRadialHeightField FailureRadialHeightTrace.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialHeight.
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
Variable Y : E -> Hom E E.
Hypotheses (da : is_norm_class_one_field N N U Z Y)
  (var : allard_local_varifold V) (stationary : var0)
  (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S).
Variables (a r d C : R).
Hypotheses (ap : 0 <= a) (rp : 0 < r)
  (radial : @aer_squared_radius R n U t rho v)
  (outside : forall x, U x -> ~ K (P x) -> r^+2 <= t x).
Local Notation g z := (a*aer_psi 4 r (t (pos z))).
Local Notation h z := (a*(2*4)/r^+2*aer_psi 3 r (t (pos z))).
Local Notation H z := (g z*(N (dz z))^+2).
Local Notation flux z := (g z*rho (pos z)*B (dz z) (T z (v (pos z)))).
Local Notation J z :=
  (a*(2*4)*aer_psi 3 r (t (pos z))*(t (pos z)/r^+2)*(N (dz z))^+2).
Local Notation exactJ z :=
  (h z*B (Z (pos z)) (T z (Z (pos z)))*(N (dz z))^+2).
Hypothesis small : forall x, U x -> measure_support mu x -> t x < r^+2 ->
  [ /\ N (disp x) <= d*r, ON (Y x-tau (P x)) <= C*r &
    N (chord x-W x) <= k*r*rho x ].
Variable cost : L -> R.
Hypothesis major : forall z, measure_support V z ->
  0 <= cost z /\ (t (pos z) < r^+2 -> tilt z <= cost z).
Local Notation alpha := (6*k*d*r+(k*r)^+2).
Local Notation beta := (192*a*d^+2*r^+2).

(** Source for [aer_failure_radial_price]: blueprint eq:ce:limitidentities.
    The tilt only contributes at points inside the cutoff. *)
Lemma aer_failure_radial_price z : measure_support V z ->
  J z <= exactJ z+alpha*J z+beta*cost z.
Proof.
move=> sz.
have [positive dominates] := major sz.
have [uz supp] := @aer_bundle_support R n m U V var z sz.
case: (ltP (t (pos z)) (r^+2))=> inside; last first.
  have bp : 0 <= beta := mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 192) ap)
    (sqr_ge0 d)) (sqr_ge0 r).
  rewrite (@aer_psi_outside R 3 _ _ isT rp inside) ?mulr0 ?mul0r ?mulr0 ?add0r.
  exact: (mulr_ge0 bp positive).
have [thin _ chord0] := small uz supp inside.
have plane := @aer_failure_radial_plane R n m U S k tube c F dp z d r thin chord0.
have tp := sqr_ge0 (rho (pos z)).
have hp : 0 <= h z.
  apply: mulr_ge0; last exact (andP (aer_psi_bounds 3 r tp)).1.
  exact (divr_ge0 (mulr_ge0 ap (mulr_ge0 (ler0n R 2) (ler0n R 4))) (sqr_ge0 r)).
have same : a*(2*4)*aer_psi 3 r (t (pos z))*(t (pos z)/r^+2) =
    h z*t (pos z) by ring.
have price := (andP (aer_failure_radial_kernel ap rp tp (ltW inside))).2.
rewrite same in price *.
exact (aer_failure_radial_cost ap hp tp price (aer_tube_tilt_nonnegative tube z)
  (dominates inside) (inner_norm_nonnegative hB _) thin plane).
Qed.

Local Lemma radial_total (H0 F0 J0 U0 I : R) :
  I <= (m%:R+m%:R*(C*r))*H0+2*F0 -> J0 <= I+alpha*J0+beta*U0 ->
  J0-m%:R*H0 <= 2*F0 + m%:R*C*r*H0 + alpha*J0 + beta*U0.
Proof. by move=> upper lower; rewrite mulrDl !mulrA in upper; lra. Qed.

(** Source for [aer_failure_radial_height]: OpenAI (2026), Lemma 7.2,
    blueprint eq:ce:limitidentities and eq:ce:limitfrequency.
    This is the estimate before passage to a limit. Use the
    chord as radius and the fourth power cutoff. The measure
    controlling tilt can be restricted to the closed disc. *)
Theorem aer_failure_radial_height (H0 F0 J0 U0 : R) :
  int (fun z => H z) H0 -> int (fun z => flux z) F0 ->
  int (fun z => J z) J0 -> int cost U0 ->
  0 <= J0 /\
  J0-m%:R*H0 <= 2*F0 + m%:R*C*r*H0 + alpha*J0 + beta*U0.
Proof.
move=> hi fi ji ui.
split.
- apply: (aer_real_integral_nonnegative var.1 ji).
  apply: (measure_almost_everywhere_mono var.1 _
    (measure_almost_everywhere_true var.1))=> z _.
  have tp := sqr_ge0 (rho (pos z)).
  have low := (andP (aer_psi_bounds 3 r tp)).1.
  have coeff := mulr_ge0 ap (mulr_ge0 (ler0n R 2) (ler0n R 4)).
  exact (mulr_ge0 (mulr_ge0 (mulr_ge0 coeff low) (divr_ge0 tp (sqr_ge0 r))) (sqr_ge0 _)).
have [I [right [D [left tr]]]] :=
  @aer_failure_radial_trace R n m U V S K k tube c F Y da var stationary
    proper ck ks a r d C ap rp radial outside small.
apply: (@radial_total H0 F0 J0 U0 I).
- apply: (aer_real_integral_le_ae var.1 left (real_total_integral_add var.1
    (real_total_integral_scale var.1 (m%:R+m%:R*(C*r)) hi)
    (real_total_integral_scale var.1 2 fi))).
  exact: (measure_almost_everywhere_mono var.1 tr
    (radon_support_complement_null var.1 var.2)).
apply: (aer_real_integral_le_ae var.1 ji (real_total_integral_add var.1
  (real_total_integral_add var.1 right (real_total_integral_scale var.1 alpha ji))
  (real_total_integral_scale var.1 beta ui))).
exact: (measure_almost_everywhere_mono var.1 aer_failure_radial_price
  (radon_support_complement_null var.1 var.2)).
Qed.
End FailureRadialHeight.
