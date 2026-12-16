(** OpenAI (2026), Propositions 7.3, 7.4 and 8.4.
    Regularity at the centre of a tube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology realfun normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric MetricSubsetBackground MeasureUP MeasureSupport
  Hom NormDifferentialUP NormClassOneUP NormRegularity RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube BaseDistance TubeMoments ProjectionMass.
From mathcomp Require Import ring lra.
From Federer Require Import FiniteCoordinates HomInner HomInnerCoordinates
  InnerNormedTopology EuclideanSubmanifoldUP MeasureBasic MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic.
From OpenAI2026aer Require Import RadialWeights TangentTensor TensorDerivative
  RelativeDerivative MeanField ReferenceWeight TubeJacobian IntegralCauchy.
From OpenAI2026aer Require Import FailedBalls NormalFrequency TubeCurvatureMoment
  CurvaturePower CurvatureCharge.
From Federer Require Import RealPower RealExponentialUP RealExponentialSealed
  RealExponentialLaws HausdorffMeasure LipschitzUP EuclideanBallVolume.
From OpenAI2026aer Require Import RegularityStatement TubeRates
  RelativeHeight FailureTent InitialInfluence CentreData CentreMass
  TubeCurvature PointwiseCurvature TubeBallMass InfluenceTransfer.
From OpenAI2026aer Require Import CentreEstimates.
From Federer Require Import EuclideanHomOperator MeasurePushforward
  TangentConeUP.
From Allard Require Import AllardFiniteTangentProjector.
From OpenAI2026aer Require Import CentreUniform LiftCurvature VariationContinuity
  MassExcess TubeScale TubePositive SelectedBudget InnerEnergy InnerTube.
From OpenAI2026aer Require Import CentreScale InfluenceMass TubeSelectedEnergy.
From OpenAI2026aer Require Import CentreExclusion CentreDensity CentreMaximum TubeMaximum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CentreRegularity.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation G := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R G (pt @^-1` U)).
Local Notation pos := (fun z : L => pt (set_val z)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Variables (S K W : set X) (k : R) (s rho : X -> R) (u : X -> E).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => P (pos z)).
Local Notation len := (fun z : L => N (pos z-P (pos z))).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Variable F : E -> Hom E E.
Hypotheses (dp : is_norm_class_one_field N N U P F)
  (integral : is_local_integral_varifold V)
  (stationary : variation U = 0%E).
Local Notation t := (fun x : X => s (P x)).
Local Notation z := (fun x : X => N (x-P x)).
Local Notation carrier := (U `&` measure_support mu).
Local Notation inside r := (carrier `&` [set x | t x < r^+2]).
Local Notation d r := (aer_relative_height carrier t z r).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation disk r := [set y : X | s y < r^+2].
Local Notation ball r := (S `&` disk r).
Variables (Xi : E -> Hom E (Hom E E)) (D : E -> Hom E E).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation h := (aer_mean_field Xi).
Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation normd := (fun y => `|(dn y : HN)|).
Local Notation curvature := (fun y => N (h y)+normd y).
Variables (p qN : nat).
Local Notation q := (qN%:R:R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation r w := (exp (-w)).
Local Notation a w := (exp (m%:R*w)).
Local Notation values := (aer_tube_values V s rho u tube F p q).
Local Notation J := ((2+(m+p.-1))%N%:R:R).
Local Notation far w := (forall y, S y -> ~ K y -> (r w)^+2 <= s y).
Local Notation estimates := (aer_centre_estimates V S s rho Xi D p).

Variable b : X.
Hypotheses (mn : (0 < m <= n)%N) (ub : U b) (sb : measure_support mu b)
  (at_b : t b = 0)
  (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S) (kw : K `<=` W)
  (p4 : (4 <= p)%N)
  (high : @is_euclidean_submanifold R n m 3 S)
  (tensor : @aer_reference_tensor R n m S Xi)
  (dh : @aer_tangential_derivative R n m S h D).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N0 := (inner_norm (@euclidean_inner_productP R m)).
Variable chart : X -> Y.
Variables (a0 b0 c C A : R) (j : nat).
Local Notation failed := (aer_failed_balls V tube chart a0 b0 c).
Local Notation i := (2*j-4)%N.
Hypotheses (coordinate : forall x, U x -> t x = (N0 (chart (P x)))^+2)
  (a0p : 0 < a0) (bp : 0 < b0) (cp : 0 < c)
  (Cp : 0 < C) (Ap : 0 < A) (order : (m+4 <= j)%N).
Variables (horizontal : X -> Y) (failures : set (Y * R)).
Local Notation foot := (fun x : X => horizontal (P x)).
Local Notation T := (fun x : X => aer_tent failures (foot x)).
Local Notation region := (horizontal @^-1` aer_influence failures).
Variables (K0 b1 L0 : R) (G0 : set Y) (graph : Y -> X).
Hypotheses (limits : aer_failure_limits failures K0) (k1 : 1 < K0)
  (bound : forall x ell, failures (x,ell) -> ell <= 1)
  (compare : forall x, U x -> N0 (foot x) <= A*rho (P x))
  (base_bound : forall x, U x -> N (P x-b) <= A*rho (P x))
  (height : forall x, U x -> measure_support mu x -> z x <= C*(T x)^+j)
  (bend : forall x, U x -> curvature (P x) <= C*(T x)^+i)
  (separation : forall x y ell, U x -> failures (y,ell) ->
    N0 (y-foot x) < ell -> failed x ell (ell^+j))
  (b1p : 0 < b1) (Lp : 0 < L0)
  (lip : is_metric_lipschitz_bound G0 graph L0)
  (inverse : forall r0, 0 < r0 <= b1 -> forall y, ball r0 y ->
    [ /\ G0 (horizontal y), graph (horizontal y) = y & N0 (horizontal y) <= A*r0 ]).

Variables (Z : E -> E) (DZ : E -> Hom E E).
Hypotheses (ow : open W)
  (field : is_norm_class_one_field N N setT Z DZ)
  (tang : forall y, S y -> norm_tangent_cone N S y (Z y))
  (zrad : forall y, S y -> W y -> Z y = rho y *: u y)
  (curv : @aer_tensor_derivative_bound R n S k Xi).

(** Source for [aer_centre_regularity]: blueprint ce:center,
    ce:weights, in:collar and in:finish. Choose the integer in the
    centre construction so that j is at least m+4. The estimates
    on the inner ball then follow from the maximum principle and
    a disjoint covering on the initial plane. *)
Theorem aer_centre_regularity :
  aer_collar_control V K W s rho u tube F Xi D p qN DZ ->
  @aer_regular_points R n m U V b.
Proof.
move=> col; apply: contrapT=> singular.
have centre := aer_centre_uniform dist dp integral stationary mn ub sb at_b
  singular proper ck ks kw p4 (ler0n R qN) high tensor dh coordinate
  a0p bp cp Cp Ap order limits k1 bound compare base_bound height bend
  separation b1p Lp lip inverse.
destruct centre as [off small raw].
destruct raw as [d0 [D0 [C0 [B1 [pos geom]]]]].
have extra := col _ _ _ _ pos geom.
destruct pos as [dd dp1 cp1 bp1].
destruct extra as [d1 [Q [c1 [alpha [K1 [signs [balls [grad estimate]]]]]]]].
destruct signs as [rp qp c0 alph kp].
have [a1 [start [out bounds]]] := aer_centre_interval qp (andP dd).1 rp
  geom balls grad estimate.
have jp : 0 < J by rewrite ltr0n.
have kp1 := mulr_ge0 (addr_ge0 ler01 qp) kp.
apply: (aer_tube_maximum_exclusion dist dp integral.1 proper ck ks p4 tensor
  ow kw field tang zrad (andP mn).2 high dh curv stationary qp (mulr_ge0 qp c0)
  (ltW cp1) (ltW dp1) start bp1 jp alph kp1 out bounds off).
- move=> e ep.
  exact (aer_centre_density ub integral stationary tube dist limits bound
    Ap Cp order compare height base_bound b1p Lp lip inverse ep).
move=> M mp.
exact (aer_centre_maximum dist dp integral stationary mn ub tensor coordinate
  a0p bp cp Cp Ap order limits k1 bound compare base_bound height bend separation mp).
Qed.
End CentreRegularity.
