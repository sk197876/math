(** OpenAI (2026), Propositions 7.3 and 7.4.
    A single interval of radii for the fixed centre. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CentreUniform.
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
Variables (p : nat) (q : R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation r w := (exp (-w)).
Local Notation a w := (exp (m%:R*w)).
Local Notation values := (aer_tube_values V s rho u tube F p q).
Local Notation J := ((2+(m+p.-1))%N%:R:R).
Local Notation far w := (forall y, S y -> ~ K y -> (r w)^+2 <= s y).
Local Notation estimates := (aer_centre_estimates V S s rho Xi D p).

(** Source for [aer_centre_control]: blueprint ce:center and
    ce:weights. The region and the relative height are fixed
    before choosing a sequence of radii. *)
Definition aer_centre_control (region : set X) :=
  [ /\ (forall x, U x -> measure_support mu x -> ~ region (P x) -> x = P x),
    (forall l e, 0 < l -> 0 < e -> exists delta, 0 < delta /\
      forall r0, 0 < r0 <= delta ->
        (Ha (ball (l*r0) `&` region) <= (e*r0^+m)%:E)%E) &
    exists d0 D0 C0 B1, [ /\ 0 < d0 <= 1, 0 < D0, 0 < C0 & 0 < B1 ] /\
      forall w A0 H0 E0 R0 M J0, r w <= d0 -> far w ->
        values w A0 H0 E0 R0 M J0 -> estimates D0 C0 B1 w A0 H0 ].

Variable b : X.
Hypotheses (mn : (0 < m <= n)%N) (ub : U b) (sb : measure_support mu b)
  (at_b : t b = 0) (singular : ~ @aer_regular_points R n m U V b)
  (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S) (kw : K `<=` W)
  (p4 : (4 <= p)%N) (qp : 0 <= q)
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
Local Notation DD := (C*A^+2).
Local Notation B := (C*2^+j).
Local Notation CC := (C*2^+i).
Local Notation cost := ((1/4)^+p*b0^+2*c/2).
Local Notation coef := ((2*B)^+(m+p.-1)/(c*a0^+p.-1*(b0/(2*B))^+2/4)).
Local Notation M1 M0 V0 := (Num.max (Num.max DD (M0+q*V0))
  (Num.max (CC/b0) (Num.max (2 * p%:R*M0) coef))).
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

(** Source for [aer_centre_uniform]: blueprint ce:weights,
    eq:ce:height, eq:ce:pointwisecurvature and eq:ce:curvature.
    At a singular point the first alternative is excluded by
    ce:constancy. Use the same witnesses for both curvature bounds. *)
Theorem aer_centre_uniform : aer_centre_control region.
Proof.
split.
- move=> x ux sx off.
  exact (aer_centre_off limits bound order height ux sx off).
- move=> l e lp ep.
  exact (aer_base_influence_density Ap Lp b1p lip inverse limits lp ep).
have [d1 [M0 [dp1 [mp mass]]]] := aer_centre_mass ub integral stationary tube dist
  limits bound Ap Cp order compare height base_bound.
have [d2 [dp2 pick]] := aer_centre_failures (curv:=curvature) dist limits k1 bound Ap Cp a0p order
  compare height bend separation.
pose V0 := L0^+m*omega*A^+m.
pose d0 := Num.min 1 (Num.min DD^-1 (Num.min b1 (Num.min d1 d2))).
have dd := mulr_gt0 Cp (exprn_gt0 2 Ap).
have cd : 0 < cost by rewrite !divr_gt0 ?mulr_gt0 ?exprn_gt0 ?divr_gt0.
have cc := mulr_gt0 Cp (exprn_gt0 i (ltr0n R 2)).
exists d0, DD, (CC^+2/cost*M0), (M1 M0 V0); split.
- split.
  + by rewrite /d0 !lt_min ltr01 invr_gt0 dd b1p dp1 dp2 ge_min lexx.
  + exact dd.
  + exact (mulr_gt0 (divr_gt0 (exprn_gt0 2 cc) cd) mp).
  by rewrite !lt_max dd.
move=> w A0 H0 E0 R0 M J0; rewrite /d0 !le_min.
move=> /andP[r1 /andP[rd /andP[rb /andP[rd1 rd2]]]] out val.
have rp : 0 < r w := real_exponential_positive laws _.
have dr : DD*r w <= 1 by rewrite mulrC -ler_pdivlMr // mul1r.
have [size bnd] := pick _ (andb_true_intro (conj rp rd2)).
apply: (aer_centre_bound_at_radius dist dp integral stationary mn ub sb at_b singular
  proper ck ks kw p4 qp high tensor dh coordinate a0p bp cp Cp Ap order
  mp r1 dr out val (mass _ (andb_true_intro (conj rp rd1)))
  (aer_reference_ball_volume Ap Lp lip inverse (andb_true_intro (conj rp rb))) _ _ bnd).
- move=> x [[ux sx] tx].
  have [sq lin _] := aer_centre_displacement tube dist limits bound Ap Cp order
    compare height (andb_true_intro (conj rp r1)) ux sx tx.
  exact (conj sq lin).
move=> x [[ux sx] tx]; exact (size x ux sx tx).
Qed.

End CentreUniform.
