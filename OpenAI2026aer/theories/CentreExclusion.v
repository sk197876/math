(** OpenAI (2026), Propositions 8.3 and 8.4.
    Exclusion of positive height for a fixed centre. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CentreExclusion.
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
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation nu := (measure_pushforward P mu).
Local Notation mass := (aer_mass_excess S nu Ha q).
Local Notation ON := (@euclidean_operator_norm R n n).
Variable DZ : E -> Hom E E.
Local Notation G0 := (@aer_horizontal_test R n m S DZ).
Local Notation defect y := (IP (DZ y) (tau y)-m%:R).
Local Notation log := (@RealExponential.logarithm R).
Local Notation m0 w y := ((r w)^+2 * (a w*aer_phi p (r w) (s y))).
Local Notation g w H0 := (((-2*w-log H0)^+20)^-1).
Local Notation estimates := (aer_centre_estimates V S s rho Xi D p).
Variables (Z : E -> E) (region : set X) (l beta : R).
Local Notation collar := (aer_collar_estimates V S s p qN DZ).
Local Notation inner := (aer_inner_bounds V S s region qN l beta).
Local Notation energy := (aer_unweighted_energy V s tube Xi D).
Local Notation centre := (aer_centre_control V K s rho u tube F Xi D p q region).
Local Notation control D0 C0 B1 d0 :=
  (forall w A H0 E0 R0 M J0, r w <= d0 -> far w ->
    values w A H0 E0 R0 M J0 -> estimates D0 C0 B1 w A H0).

(** Source for [aer_collar_control]: blueprint in:collar,
    eq:in:collarestimates, and in:frequency, eq:in:horizontalfrequency.
    The two multipliers and the base comparison hold on one interval
    determined after fixing the constants of Proposition 7.4. *)
Definition aer_collar_control :=
  forall d0 D0 C0 B1, [ /\ 0 < d0 <= 1, 0 < D0, 0 < C0 & 0 < B1 ] ->
    control D0 C0 B1 d0 ->
    exists d1 Q c alpha K1, [ /\ 0 < d1, 0 <= Q, 0 <= c,
      0 < alpha <= 1 & 0 <= K1 ] /\
      ball d1 `<=` K /\
      (forall w, r w <= d1 ->
        forall y, S y -> W y -> s y < (r w)^+2 ->
        ON (G0 y) <= Q /\ ON (G0 y-tau y) <= Q*(r w)^+2) /\
      forall w A H0 E0 R0 M J0, r w <= d1 -> far w ->
        values w A H0 E0 R0 M J0 -> estimates D0 C0 B1 w A H0 ->
        collar Q c alpha K1 w A H0 E0 R0.

(** Source for [aer_inner_control]: blueprint in:finish,
    eq:in:selectedenergy to eq:in:influencemass. The constants for
    the smaller ball may depend on the bound for the energy. *)
Definition aer_inner_control :=
  forall L0, 0 < L0 -> exists C d0 eps, [ /\ 0 < C, 0 < d0, 0 < eps &
    forall r0 H0, 0 < r0 <= d0 -> 0 < H0 -> H0/r0^+2 <= eps ->
      energy r0 H0 L0 -> inner r0 H0 C ].

Hypotheses (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S) (kw : K `<=` W) (ow : open W)
  (p4 : (4 <= p)%N) (mn : (m <= n)%N)
  (field : is_norm_class_one_field N N setT Z DZ)
  (tang : forall y, S y -> norm_tangent_cone N S y (Z y))
  (zrad : forall y, S y -> W y -> Z y = rho y *: u y)
  (high : @is_euclidean_submanifold R n m 3 S)
  (tensor : @aer_reference_tensor R n m S Xi)
  (dh : @aer_tangential_derivative R n m S h D)
  (curv : @aer_tensor_derivative_bound R n S k Xi).

(** Source for [aer_centre_exclusion]: blueprint in:finish,
    proof of Proposition 8.4. First apply the two collar estimates.
    Choose the constants for the inner ball only after bounding the
    frequency and selecting the radii. *)
Theorem aer_centre_exclusion :
  0 < l < 1 -> 2 < beta -> centre ->
  aer_collar_control -> aer_inner_control -> False.
Proof.
move=> l01 b2 centre0 col local.
destruct centre0 as [off small raw].
destruct raw as [d0 [D0 [C0 [B1 [pos geom]]]]].
have extra := col _ _ _ _ pos geom.
destruct pos as [dd dp1 cp bp].
destruct extra as [d1 [Q [c [alpha [K1 [signs [balls [grad bound]]]]]]]].
destruct signs as [rp qp c0 alph kp].
have [a0 [start [out bounds]]] := aer_centre_interval qp (andP dd).1 rp
  geom balls grad bound.
have jp : 0 < J by rewrite ltr0n.
have kp1 := mulr_ge0 (addr_ge0 ler01 qp) kp.
have comparison := aer_comparison_from_inner_energy dist dp integral.1 proper ck ks
  p4 tensor high dh (ltW cp) start bp out bounds local.
exact (aer_tube_positive_height_excluded dist dp integral.1 proper ck ks p4 tensor
  ow kw field tang zrad mn high dh curv stationary qp (mulr_ge0 qp c0)
  (ltW cp) (ltW dp1) start bp jp alph kp1 out bounds l01 b2
  (fun x ux sx _ => off x ux sx) (fun e ep => small l e (andP l01).1 ep)
  comparison).
Qed.

End CentreExclusion.
