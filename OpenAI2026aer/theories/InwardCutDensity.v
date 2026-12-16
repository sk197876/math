(** OpenAI (2026), Lemma 8.1. The uniform local density bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  TangentConeUP MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardProjectionContinuity AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightCurvatureSecondForm.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral.

From Federer Require Import TensorUP HomNormBound InnerCauchy InnerNormInequalities
  HomInnerCoordinates.
From Allard Require Import AllardOrthogonalProjectors AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From MK2 Require Import HeightNearestIdentity.
From OpenAI2026aer Require Import TiltBlock TiltSpectrum ShapeTrace NormalTrace
  ReferenceWeight InwardCutCost.
From Federer Require Import MetricClosedBalls MeasureUP MeasureBasic MeasureSupport
  MeasureIntegralUP MeasurePushforward MeasureDensity SummableRealFunctionUP
  CharacteristicFunctionUP CharacteristicFunctionSealed BorelFunctionUP BorelFunctionBasic
  BorelRegularMeasureUP RadonBorelRegularity TopologicalBorel.
From Allard Require Import AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalLimitStationary.
From OpenAI2026aer Require Import SelectionChart TubeStationarity InwardCutField
  InwardCutPlane InwardCutoffProfile InwardCutIntegral.
From Federer Require Import NormCoordinateSystemUP CoveringFamilyUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import CentreDensity SelectionMeasure CoordinateGradient BaseDistance
  InwardChartRadius InwardMesh InwardCutBalls InwardCutLocal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCutDensity.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable S : set X.
Variable U : set X.
Variable k : R.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation F := (fun z : L => p (pos z)).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Variable Xi : E -> J.
Variable D : E -> H.
Local Notation h := (@aer_mean_field R n Xi).
Local Notation dn := (@aer_normal_derivative R n m S D).
Variable curved : bool.
Local Notation G := (projection_grassmann R n m).
Local Notation basis := (@coordinate_basisP R n).
Local Notation P T := (set_val (T : G) : Hom E E).
Local Notation IP := (hom_inner hB hB basis).
Local Notation HS := (hom_norm hB hB basis).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation z := (fun x : X => x-p x).
Local Notation surface := (aer_tube_manifold tube).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation wt := (@aer_tube_weight R n m S U Xi D curved).
Local Notation normd := (fun y => `|(dn y : HN)|).
Local Notation curvature := (fun y => N (h y)+normd y).
Local Notation T := (fun v : L => (inc v).2).
Local Notation Q := (fun v : L => P (T v)).
Variables (V : set L -> \bar R) (P0 : E -> H).
Hypotheses (mn : (m <= n)%N) (geo : aer_selection_tube k S Xi D curved V P0).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation carrier := (U `&` measure_support mu).
Local Notation proj w := (measure_pushforward F (measure_with_density V (real_total_integrand w))).
Local Notation tau := (fun A => (proj tilt A + proj wt A)%E).
Local Notation cb := (@metric_closed_ball R X).
Variables (f df : R -> R) (M B0 : R).
Hypotheses (profile : aer_inward_profile f df M) (bn : 0 <= B0).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T0 := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Variables (W : set X) (A Q0 : set Y) (phi : E -> T0) (psi : T0 -> E).
Local Notation centre := (psi 0).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (origin : A 0) (ub : U centre) (cq : compact Q0) (qa : Q0 `<=` A).
Variables (s rho : X -> R) (v0 : X -> X).
Hypotheses (dist : @aer_base_distance R n U m S W s rho v0)
  (normal : @aer_inward_normal R m n A psi rho).
Local Notation ob := (@metric_open_ball R Y).
Local Notation disk := (@metric_closed_ball R Y).
Local Notation patch y l := (psi @` ob y (4*(5* l))).
Local Notation near r := (forall x, NT x < r -> Q0 x).
Local Notation size := (fun r b => forall x, carrier x -> s (p x) < r^+2 ->
  N (z x) <= b /\ curvature (p x) <= B0*b).
Local Notation cost := (aer_inward_cut_cost m%:R k B0 (16*M)).


(** Source for [aer_inward_cut_density]: blueprint eq:in:localdensity.
    First fix the outer radius factor. The uniform growth
    bound from monotonicity applies to the ambient ball of
    radius twice the cut-off radius plus the height. *)
Theorem aer_inward_cut_density :
  exists L0 X0 d, [ /\ 20 <= L0, 0 <= X0, 0 < d &
    forall r l b y, 0 < r <= d -> 0 < l <= r -> 0 <= b <= l ->
      4*k*b <= 1 -> near r -> size r b -> NT y < r ->
      (forall x, disk y (L0* l) x -> NT x < r) ->
      (tau (patch y l) <= (X0*(b/l)^+2* l^+m)%:E)%E ].
Proof.
have [_ [_ [_ [_ [_ [integral [stationary _]]]]]]] := geo.
have [C [L0 [a [large wide ap balls]]]] :=
  @aer_inward_cut_balls R m n S W A phi psi chart origin.
have [d [M0 [dp [mp grow]]]] := @aer_support_ball_growth R n m U V centre ub
  integral stationary (aer_tube_open tube).
pose H := 41*C.
have cp := lt_le_trans ltr01 large.
have hp : 0 < H by rewrite /H mulr_gt0 // ltr0n.
have nn := @aer_inward_cut_positive R m%:R k B0 (16*M) (ler0n R m).
exists L0,(cost*(M0*H^+m)),(Num.min a (Num.min 1 (d/H))); split=> //.
- exact (mulr_ge0 nn (ltW (mulr_gt0 mp (exprn_gt0 m hp)))).
- by rewrite !lt_min ap ltr01 divr_gt0.
move=> r l b y /andP[rp small] /andP[lp lr] /andP[nb bl] thin room close ny fit.
rewrite !le_min in small; move/andP: small=> [ra /andP[r1 rd]].
rewrite ler_pdivlMr // mulrC in rd.
have [centre0 inner outer] := balls r l y (andb_true_intro (conj lp lr)) ra ny fit.
have centre1 : cb centre d (psi y).
  rewrite /metric_closed_ball /= inner_metric_distanceE -(inner_normN hB (centre-psi y)) opprB.
  apply: (le_trans centre0); apply: (le_trans _ rd).
  by apply: (ler_wpM2r (ltW rp)); rewrite /H; lra.
pose H0 := 20*C* l.
have ll := ler_peMl (ltW lp) large.
have less : l <= H0 by rewrite /H0 -mulrA; lra.
have ball : 0 < 2*H0+b <= d.
  apply/andP; split; first by lra.
  apply: (le_trans _ (le_trans (ler_wpM2l (ltW hp) lr) rd)).
  by rewrite /H /H0 -!mulrA; lra.
have mass := grow _ _ centre1 ball.
have cap : 2*H0+b <= H* l by rewrite /H /H0 -!mulrA; lra.
have density : (mu (cb (psi y) (2*H0+b)) <= ((M0*H^+m)* l^+m)%:E)%E.
  apply: (le_trans mass); rewrite lee_fin -mulrA -exprMn.
  exact (ler_wpM2l (ltW mp)
    (lerXn2r m (ltW (andP ball).1) (ltW (mulr_gt0 hp lp)) cap)).
pose K := disk y (L0* l).
have inA x (kx : K x) := @qa _ (room _ (fit x kx)).
have ck := aer_chart_compact_image chart (@euclidean_closed_metric_ball_compact R m y (L0* l)) inA.
have into : psi @` K `<=` S.
  by move=> _ [x kx <-]; exact (norm_coordinate_backward_membership chart (inA x kx)).1.
have sub : ob y (4*(5* l)) `<=` Q0.
  move=> x nx; apply: room; apply: fit.
  by apply: (le_trans (ltW nx)); have := ler_wpM2r (ltW lp) wide; lra.
have bp := (aer_selection_image chart cq qa).2 _ sub (open_borel_set
  (@metric_open_ball_open R Y y (4*(5* l)))).
have near0 y0 (hit : patch y l y0) : N (y0-psi y) <= H0.
  by move: hit=> [x hx <-]; exact (inner x hx).
have height x (cx : carrier x) (hit : (psi @` K) (p x)) :
    N (z x) <= b /\ curvature (p x) <= B0*b.
  apply: (close x cx); move: hit=> [a0 ka eqn].
  rewrite -eqn (aer_inward_chart_square chart dist normal (inA _ ka)).
  by have := inner_norm_nonnegative hA a0; have := fit _ ka; rewrite !expr2; nra.
have raw := @aer_inward_cut_local R n m S U k tube Xi D curved V P0 mn geo
  f df M B0 l b H0 (psi y) profile bn (andb_true_intro (conj lp (le_trans lr r1)))
  less thin (patch y l) (psi @` K) bp ck into near0 outer height _ density.
have eqn : cost*(b/l)^+2*(M0*H^+m* l^+m) = cost*(M0*H^+m)*(b/l)^+2* l^+m by ring.
by rewrite eqn in raw.
Qed.
End InwardCutDensity.
