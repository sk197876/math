(** OpenAI (2026), Lemma 8.1.
    A common interval for the two multipliers. *)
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

From OpenAI2026aer Require Import NormalFrequency TubeTilt TubeMoments InwardBootstrap
  CollarConclusion CollarTotal.

From Allard Require Import AllardLocalIntegralDensity.
From OpenAI2026aer Require Import MassLinear CollarReference.

From OpenAI2026aer Require Import CentreExclusion CollarSplit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CollarInterval.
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
Local Notation collar := (aer_collar_estimates V S s p qN DZ).
Local Notation wt := (@aer_tube_weight R n m S U Xi D true).
Local Notation ref w Z0 := (is_measure_integral V (real_total_integrand
  (fun z => (r w)^+2 * (a w*aer_phi p (r w) (t (pos z))*wt z))) Z0%:E).
Hypotheses (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S) (p4 : (4 <= p)%N).
Local Notation control D0 C0 B1 d0 :=
  (forall w A H0 E0 R0 M J0, r w <= d0 -> far w ->
    values w A H0 E0 R0 M J0 -> estimates D0 C0 B1 w A H0).
Local Notation split_at := (aer_collar_split V S s p qN DZ).

(** Source for [aer_collar_interval]: blueprint in:collar,
    eq:in:collarestimates. First choose the constants of the
    cover and the threshold of the signed estimate. Reduce the
    radius only after obtaining the common bound for delta. *)
Theorem aer_collar_interval :
  (0 < qN)%N ->
  (forall d0 D0 C0 B1, [ /\ 0 < d0 <= 1, 0 < D0, 0 < C0 & 0 < B1 ] ->
    control D0 C0 B1 d0 ->
    exists d1 Q C B L0 t0,
      [ /\ 0 < d1, 0 <= Q, 1+C0 <= C, 1 <= B & B1 <= B ] /\
      0 <= L0 /\ L0*(1+C) <= B /\
      ball d1 `<=` K /\
      (forall w, r w <= d1 ->
        forall y, S y -> W y -> s y < (r w)^+2 ->
        ON (G0 y) <= Q /\ ON (G0 y-tau y) <= Q*(r w)^+2) /\
      forall w A H0 E0 R0 M J0, r w <= d1 -> far w ->
        values w A H0 E0 R0 M J0 -> estimates D0 C0 B1 w A H0 ->
        forall Z0, ref w Z0 -> split_at Q C B L0 t0 w E0 R0 Z0) ->
  aer_collar_control V K W s rho u tube F Xi D p qN DZ.
Proof.
move=> qp data d0 D0 C0 B1 pos geom.
destruct (data _ _ _ _ pos geom) as
  [d1 [Q [C [B [L0 [t0 [signs [lp [large [balls [grad split0]]]]]]]]]]].
destruct pos as [dd dp0 cp0 bp1].
destruct signs as [rp qp0 c0 b1 bb].
have c1 := le_trans (ler_wpDr (ltW cp0) (lexx 1)) c0.
have cp := le_trans ler01 c1.
have [delta [small result]] := aer_collar_from_split tube dist dp integral Xi D DZ
  proper ck ks p4 t0 qp qp0 c1 b1 lp large.
pose bound := Num.min d1 (Num.min d0 (delta/B1)).
have bp : 0 < bound by rewrite /bound !lt_min rp (andP dd).1 divr_gt0.
have bd : bound <= d1 by rewrite /bound ge_min lexx.
have cc : 0 <= aer_collar_constant C.
  rewrite /aer_collar_constant le_max.
  apply/orP; left; exact (addr_ge0 (mulr_ge0 cp (addr_ge0 ler01 cp)) (addr_ge0 ler01 cp)).
exists bound, Q, (aer_collar_constant C), (1/4), (2*B).
split.
- split=> //.
  + by rewrite divr_gt0 ?ltr0n // ler_pdivrMr ?ltr0n // mul1r ler1n.
  exact (mulr_ge0 (ler0n R 2) (le_trans ler01 b1)).
split.
- move=> y [sy iy]; apply: balls; split=> //.
  exact (lt_le_trans iy (lerXn2r 2 (ltW bp) (ltW rp) bd)).
split; first by move=> w rw; exact (grad w (le_trans rw bd)).
move=> w A H0 E0 R0 M J0; rewrite /bound !le_min.
move=> /andP[rd /andP[rd0 small0]] outer val est.
have [_ _ _ [_ disk0 _ _] _] := est.
have below : d (r w) <= delta.
  rewrite ler_pdivlMr // mulrC in small0.
  exact (le_trans disk0 small0).
exact (result _ _ _ _ _ _ _ _ _ _ (ltW cp0) c0 bb (le_trans rd0 (andP dd).2)
  below outer val est (split0 _ _ _ _ _ _ _ rd outer val est)).
Qed.

End CollarInterval.
