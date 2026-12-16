(** OpenAI (2026), Propositions 7.3 and 7.4.
    The two curvature estimates and the height estimates at one radius. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CentreEstimates.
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

(** Source for [aer_centre_estimates]: blueprint ce:weights,
    eq:ce:height, eq:ce:pointwisecurvature, eq:ce:curvature,
    and in:bootstrap, after eq:in:largefrequency. We use the
    relative supremum of the displacement for delta. *)
Definition aer_centre_estimates (D0 C0 B1 w A H0 : R) :=
  [ /\ 0 < H0, `|A| <= B1*(r w)^+2,
    aer_weighted_curvature V S s p (r w) (a w) C0 h normd,
    [ /\ 0 < d (r w) <= 1, d (r w) <= B1*r w,
      H0/(r w)^+2 <= B1*(d (r w))^+2 &
      real_power (d (r w)) J <= B1*(H0/(r w)^+2) ] &
    forall x, U x -> t x < (r w)^+2 ->
      curvature (P x) <= B1*(d (r w)*r w) /\
      (measure_support mu x -> z x <= d (r w)*r w /\ z x <= D0*rho (P x)) ].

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

(** Source for [aer_centre_bound_at_radius]: blueprint ce:weights,
    eq:ce:height to eq:ce:curvature. All the constants in these
    estimates are independent of the radius. *)
Lemma aer_centre_bound_at_radius (w A0 H0 E0 R0 M J0 M0 V0 : R) :
  let radius := r w in
  0 < M0 -> radius <= 1 -> DD*radius <= 1 -> far w ->
  values w A0 H0 E0 R0 M J0 ->
  (V (base @^-1` (disk radius)) <= (M0*radius^+m)%:E)%E ->
  (Ha (ball radius) <= (V0*radius^+m)%:E)%E ->
  (forall x, inside radius x ->
    z x <= DD*t x /\ z x <= DD*rho (P x)) ->
  (forall x, inside radius x -> 0 < z x ->
    exists ell, [ /\ 0 < ell <= 1, 4*(a0*ell) <= radius/2,
      z x <= B*ell^+j & failed x ell (ell^+j) ]) ->
  (forall x, U x -> t x < radius^+2 -> 0 < curvature (P x) ->
    exists ell, [ /\ 0 < ell <= 1, 4*(a0*ell) <= radius/2,
      curvature (P x) <= CC*ell^+i & failed x ell (ell^+j) ]) ->
  aer_centre_estimates DD (CC^+2/cost*M0) (M1 M0 V0) w A0 H0.
Proof.
move=> radius mp r1 dr out val mass vol height size bend.
have rp : 0 < radius := real_exponential_positive laws _.
have dd := mulr_gt0 Cp (exprn_gt0 2 Ap).
have pp := leq_trans (erefl true : (0 < 4)%N) p4.
have p2 := leq_trans (erefl true : (2 <= 4)%N) p4.
have p3 := leq_trans (erefl true : (3 <= 4)%N) p4.
have jp := leq_trans (erefl true : (0 < 4)%N) (leq_trans (leq_addl m 4) order).
have inW : forall y, ball radius y -> W y.
  move=> y [sy lt]; apply: kw; apply: contrapT=> ny.
  have le := out y sy ny.
  by move: le; rewrite leNgt lt.
have ma := aer_tube_ball_mass dist integral.1 pp qp val inW mass vol.
have fail : forall x, inside radius x -> 0 < z x -> exists ell g : R,
    [ /\ 0 < ell, 4*(a0*ell) <= radius/2, z x <= B*g, g <= ell &
      failed x ell g ].
  move=> x ix zx.
  have [ell [/andP[ep e1] small large data]] := size x ix zx.
  exists ell, (ell^+j); split=> //.
  by move: (aer_witness_power (andb_true_intro (conj (ltW ep) e1)) jp); rewrite expr1.
have [hp /andP[dpos dsmall] ht hi lo] :=
  aer_tube_height_bounds dist dp integral stationary mn ub sb at_b singular
    coordinate a0p bp cp (mulr_gt0 Cp (exprn_gt0 j (ltr0n R 2)))
    p2 (ltW dd) val mass (fun x ix => (height x ix).1) fail.
have cc := ltW (mulr_gt0 Cp (exprn_gt0 i (ltr0n R 2))).
have away : forall x, U x -> ~ K (P x) -> radius^+2 <= t x.
  move=> x ux; exact (out (P x) (aer_tube_range tube ux)).
have smallmass : (V (base @^-1` (disk radius)) <= M0%:E)%E.
  apply: (le_trans mass); rewrite lee_fin.
  exact (ler_piMr (ltW mp) (exprn_ile1 m (ltW rp) r1)).
have wc := aer_tube_weighted_curvature dist dp integral.1 proper ck ks
  rp p3 away high tensor dh coordinate (real_exponential_positive laws (m%:R*w))
  a0p bp cp cc order smallmass bend.
split; [exact hp | | exact wc | | ].
- apply: (le_trans ma (ler_wpM2r (sqr_ge0 _) _)).
  by rewrite !le_max lexx !orbT.
- split; first by rewrite dpos (le_trans dsmall dr).
  + apply: (le_trans dsmall (ler_wpM2r (ltW rp) _)).
    by rewrite !le_max lexx.
  + apply: (le_trans hi (ler_wpM2r (sqr_ge0 _) _)).
    by rewrite !le_max lexx !orbT.
  apply: (le_trans lo (ler_wpM2r (divr_ge0 (ltW hp) (sqr_ge0 _)) _)).
  by rewrite !le_max lexx !orbT.
move=> x ux tx; split; last first.
  move=> sx; have ix : inside radius x := conj (conj ux sx) tx.
  exact (conj (ht x ix) (height x ix).2).
have ptwise := aer_pointwise_curvature integral.1 rp (Xi:=Xi) (D:=D) coordinate
  a0p bp cp cc order (fun y uy sy ty => ht y (conj (conj uy sy) ty))
  (ltW dpos) ux tx (bend x ux tx).
apply: (le_trans ptwise (ler_wpM2r (ltW (mulr_gt0 dpos rp)) _)).
by rewrite !le_max lexx !orbT.
Qed.
End CentreEstimates.
