(** OpenAI (2026), Propositions 7.3, 7.4 and 8.4.
    A direct pointwise estimate at the selected radii. *)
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
From OpenAI2026aer Require Import InnerMaximum MeanCurvatureMoment
  InnerConfiguration TubeSelectedEnergy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CentreMaximum.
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
Variables (S W : set X) (k : R) (s rho : X -> R) (u : X -> E).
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
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation disk r := [set y : X | s y < r^+2].
Local Notation ball r := (S `&` disk r).
Variables (Xi : E -> Hom E (Hom E E)) (D : E -> Hom E E).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation h := (aer_mean_field Xi).
Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation normd := (fun y => `|(dn y : HN)|).
Local Notation curvature := (fun y => N (h y)+normd y).
Variable b : X.
Hypotheses (mn : (0 < m <= n)%N) (ub : U b)
  (tensor : @aer_reference_tensor R n m S Xi).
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
Local Notation cost := (b0^+2*c/2).
Variables (horizontal : X -> Y) (failures : set (Y * R)).
Local Notation foot := (fun x : X => horizontal (P x)).
Local Notation T := (fun x : X => aer_tent failures (foot x)).
Local Notation region := (horizontal @^-1` aer_influence failures).
Variable K0 : R.
Hypotheses (limits : aer_failure_limits failures K0) (k1 : 1 < K0)
  (bound : forall x ell, failures (x,ell) -> ell <= 1)
  (compare : forall x, U x -> N0 (foot x) <= A*rho (P x))
  (base_bound : forall x, U x -> N (P x-b) <= A*rho (P x))
  (height : forall x, U x -> measure_support mu x -> z x <= C*(T x)^+j)
  (bend : forall x, U x -> curvature (P x) <= C*(T x)^+i)
  (separation : forall x y ell, U x -> failures (y,ell) ->
    N0 (y-foot x) < ell -> failed x ell (ell^+j)).
Local Notation energy := (aer_unweighted_energy V s tube Xi D).
Local Notation big r := (base @^-1` (disk (3*r/4))).

(** Source for [aer_centre_maximum]: blueprint in:finish,
    eq:in:selectedenergy to eq:in:highermoment. Instead of summing
    moments of distances to configurations, apply Lemma 2.1(4)
    to the squared displacement with the radial factor. *)
Theorem aer_centre_maximum (L0 : R) :
  0 < L0 -> exists d C0, 0 < d /\ 0 < C0 /\
    forall r H, 0 < r <= d -> 0 < H -> energy r H L0 ->
    forall x, U x -> measure_support mu x -> t x < (1/4*r)^+2 ->
      (z x)^+2 <= C0*H.
Proof.
move=> lp.
have [d1 [M0 [dp1 [mp mass]]]] := aer_centre_mass ub integral stationary tube dist
  limits bound Ap Cp order compare height base_bound.
have mass0 r : 0 < r <= d1 -> (V (big r) <= (M0*r^+m)%:E)%E.
  move=> rr; have rp := (andP rr).1.
  have le : 3*r/4 <= r by lra.
  have pos : 0 < 3*r/4 by rewrite divr_gt0 ?mulr_gt0.
  have rr' : 0 < 3*r/4 <= d1 by rewrite pos (le_trans le (andP rr).2).
  apply: (le_trans (mass _ rr')); rewrite lee_fin.
  exact (ler_wpM2l (ltW mp) (lerXn2r m (ltW pos) (ltW rp) le)).
have [d2 [dp2 pick]] := aer_centre_failures (curv:=curvature) dist limits k1 bound
  Ap Cp a0p order compare height bend separation.
have pc : 0 < cost by rewrite divr_gt0 ?mulr_gt0 ?exprn_gt0.
have cc := ltW (mulr_gt0 Cp (exprn_gt0 i (ltr0n R 2))).
have cost0 := divr_ge0 (sqr_ge0 CC) (ltW pc).
have coeff := mulr_ge0 cost0 (ltW lp).
have dd := mulr_ge0 (ltW Cp) (sqr_ge0 A).
have linear x (ux : U x) (sx : measure_support mu x) (tx : t x < 1) :
    z x <= DD*rho (P x).
  have one : 0 < (1:R) <= 1 by rewrite ltr01 lexx.
  have tx' : t x < 1^+2 by rewrite expr1n.
  by have [_ low _] := aer_centre_displacement tube dist limits bound Ap Cp order
    compare height one ux sx tx'.
have mean := aer_mean_field_value (andP mn).2 (aer_tube_manifold tube) tensor.
have [d3 [dp3 applyMean]] := aer_inner_maximum tube integral stationary (andP mn).1
  dist dp ub (ltW Ap) dd coeff dp1 base_bound linear mean mass0 L0.
exists (Num.min 1 (Num.min d2 d3)), (2*(L0+M0)/(omega*(1/16)^+m)).
split; first by rewrite !lt_min ltr01 dp2 dp3.
split.
- have op := (euclidean_unit_ball_volumeE R m).2.
  by rewrite divr_gt0 ?mulr_gt0 ?addr_gt0 ?exprn_gt0 ?divr_gt0.
move=> r H; rewrite !le_min=> /andP[rp /andP[r1 /andP[rd2 rd3]]] hp en.
have [B0 [bi high]] := aer_inner_second_moment integral en.
have le : 3*r/4 <= r by lra.
have pos : 0 < 3*r/4 by rewrite divr_gt0 ?mulr_gt0.
have rr2 : 0 < 3*r/4 <= d2 by rewrite pos (le_trans le rd2).
have [_ data] := pick _ rr2.
have bound0 := le_trans high (ler_piMr (ltW (mulr_gt0 lp hp)) (exprn_ile1 m (ltW rp) r1)).
apply: (applyMean _ _ _ (andb_true_intro (conj rp rd3)) (ltW hp) bi high).
move=> x ux _ tx.
have cur := aer_mean_curvature_moment integral.1 pos (Xi:=Xi) (D:=D) coordinate
  a0p bp cp cc order bi ux tx (data _ ux tx).
rewrite -[_*H]mulrA; exact (le_trans cur (ler_wpM2l cost0 bound0)).
Qed.

End CentreMaximum.
