(** OpenAI (2026), Proposition 7.4. The common range of the centre and maximum estimates *)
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

From OpenAI2026aer Require Import InnerMaximum MeanCurvatureMoment
  InnerConfiguration TubeSelectedEnergy CentreUniform InwardLocalSeparation.
Import OpenAI2026aer.RegularityStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardLocalBounds.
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
  (separation : @aer_inward_local_separation R n m U V S k s tube horizontal chart
    failures a0 b0 c j)
  (b1p : 0 < b1) (Lp : 0 < L0)
  (lip : is_metric_lipschitz_bound G0 graph L0)
  (inverse : forall r0, 0 < r0 <= b1 -> forall y, ball r0 y ->
    [ /\ G0 (horizontal y), graph (horizontal y) = y & N0 (horizontal y) <= A*r0 ]).


Local Notation control := (aer_centre_control V K s rho u tube F Xi D p q region).
Local Notation energy := (aer_unweighted_energy V s tube Xi D).
Local Notation big r := (base @^-1` (disk (3*r/4))).
Local Notation price := (b0^+2*c/2).


(** Source for [aer_inward_local_bounds]: blueprint ce:weights,
    eq:ce:height to eq:ce:curvature, and in:finish,
    eq:in:selectedenergy to eq:in:highermoment. Choose the mass
    and witness radii once. The estimate for the maximum needs
    the curvature witness at three quarters of the working
    radius. *)
Theorem aer_inward_local_bounds :
  control /\ forall M, 0 < M -> exists d C0, 0 < d /\ 0 < C0 /\
    forall r H, 0 < r <= d -> 0 < H -> energy r H M ->
    forall x, U x -> measure_support mu x -> t x < (1/4*r)^+2 ->
      (z x)^+2 <= C0*H.
Proof.
have [d1 [M0 [dp1 [mp mass]]]] := aer_centre_mass ub integral stationary tube dist
  limits bound Ap Cp order compare height base_bound.
have [d2 [dp2 pick]] := aer_inward_local_witness (curv:=curvature) dist
  limits k1 bound Ap Cp a0p order compare height bend separation.
have dd := mulr_gt0 Cp (exprn_gt0 2 Ap).
have cc := mulr_gt0 Cp (exprn_gt0 i (ltr0n R 2)).
have one : 0 < (1:R) <= 1 by rewrite ltr01 lexx.
have control0 r0 (rr : 0 < r0 <= 1) x (ux : U x) (sx : measure_support mu x)
    (tx : t x < r0^+2) :=
  aer_centre_displacement tube dist limits bound Ap Cp order compare height rr ux sx tx.
split.
- split.
  + by move=> x ux sx off; exact (aer_centre_off limits bound order height ux sx off).
  + by move=> l e lp ep; exact (aer_base_influence_density Ap Lp b1p lip inverse limits lp ep).
  pose V0 := L0^+m*omega*A^+m.
  pose d0 := Num.min 1 (Num.min DD^-1 (Num.min b1 (Num.min d1 d2))).
  have cd : 0 < cost by rewrite !divr_gt0 ?mulr_gt0 ?exprn_gt0 ?divr_gt0.
  exists d0, DD, (CC^+2/cost*M0), (M1 M0 V0); split.
  + split.
    * by rewrite /d0 !lt_min ltr01 invr_gt0 dd b1p dp1 dp2 ge_min lexx.
    * exact dd.
    * exact (mulr_gt0 (divr_gt0 (exprn_gt0 2 cc) cd) mp).
    by rewrite !lt_max dd.
  move=> w A0 H0 E0 R1 M J0; rewrite /d0 !le_min.
  move=> /andP[r1 /andP[rd /andP[rb /andP[rd1 rd2]]]] out val.
  have rp : 0 < r w := real_exponential_positive laws _.
  have dr : DD*r w <= 1 by rewrite mulrC -ler_pdivlMr // mul1r.
  have [size bnd] := pick _ (introT andP (conj rp rd2)).
  apply: (aer_centre_bound_at_radius dist dp integral stationary mn ub sb at_b singular
    proper ck ks kw p4 qp high tensor dh coordinate a0p bp cp Cp Ap order
    mp r1 dr out val (mass _ (introT andP (conj rp rd1)))
    (aer_reference_ball_volume Ap Lp lip inverse (introT andP (conj rp rb))) _ _ bnd).
  + move=> x [[ux sx] tx].
    have [sq lin _] := control0 _ (introT andP (conj rp r1)) x ux sx tx.
    exact (conj sq lin).
  by move=> x [[ux sx] tx]; exact (size x ux sx tx).
move=> M pos.
have reduce (r0 d : R) (rr : 0 < r0 <= d) : 0 < 3*r0/4 <= d /\ 3*r0/4 <= r0.
  by move: rr=> /andP[low hi]; split; [apply/andP; split | ]; lra.
have mass0 r0 (rr : 0 < r0 <= d1) : (V (big r0) <= (M0*r0^+m)%:E)%E.
  have [inner le] := reduce _ _ rr.
  apply: (le_trans (mass _ inner)); rewrite lee_fin.
  exact (ler_wpM2l (ltW mp) (lerXn2r m (ltW (andP inner).1) (ltW (andP rr).1) le)).
have pc : 0 < price by rewrite divr_gt0 ?mulr_gt0 ?exprn_gt0.
have price0 := divr_ge0 (sqr_ge0 CC) (ltW pc).
have coeff := mulr_ge0 price0 (ltW pos).
have linear x (ux : U x) (sx : measure_support mu x) (tx : t x < 1) :
    z x <= DD*rho (P x).
  have tx' : t x < 1^+2 by rewrite expr1n.
  by have [_ low _] := control0 _ one x ux sx tx'.
have mean := aer_mean_field_value (andP mn).2 (aer_tube_manifold tube) tensor.
have [d3 [dp3 applyMean]] := aer_inner_maximum tube integral stationary (andP mn).1
  dist dp ub (ltW Ap) (ltW dd) coeff dp1 base_bound linear mean mass0 M.
exists (Num.min 1 (Num.min d2 d3)), (2*(M+M0)/(omega*(1/16)^+m)).
split; first by rewrite !lt_min ltr01 dp2 dp3.
split.
- have op := (euclidean_unit_ball_volumeE R m).2.
  by rewrite divr_gt0 ?mulr_gt0 ?addr_gt0 ?exprn_gt0 ?divr_gt0.
move=> r0 H0; rewrite !le_min=> /andP[rp /andP[r1 /andP[rd2 rd3]]] hp en.
have [B0 [bi upper]] := aer_inner_second_moment integral en.
have [inner _] := reduce _ _ (introT andP (conj rp rd2)).
have [_ data] := pick _ inner.
have bound0 := le_trans upper (ler_piMr (ltW (mulr_gt0 pos hp)) (exprn_ile1 m (ltW rp) r1)).
apply: (applyMean _ _ _ (introT andP (conj rp rd3)) (ltW hp) bi upper).
move=> x ux _ tx.
have cur := aer_mean_curvature_moment integral.1 (andP inner).1 (Xi:=Xi) (D:=D) coordinate
  a0p bp cp (ltW cc) order bi ux tx (data _ ux tx).
rewrite -[_*H0]mulrA; exact (le_trans cur (ler_wpM2l price0 bound0)).
Qed.
End InwardLocalBounds.
