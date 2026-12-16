(** OpenAI (2026), Lemma 8.1. The local test for the two projected charges. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCutLocal.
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
Variables (f df : R -> R) (M B0 l b r : R) (a : X).
Hypotheses (profile : aer_inward_profile f df M)
  (bn : 0 <= B0) (range : 0 < l <= 1) (wide : l <= r)
  (small : 4*k*b <= 1).
Local Notation u := (b/l).
Local Notation cost := (aer_inward_cut_cost m%:R k B0 (16*M)).
Local Notation w := (@aer_inward_cut R n S a f r).
Local Notation d := (fun x : X => N (p x-a)).
Variables (patch K : set X).
Hypotheses (bp : borel_set patch) (ck : compact K) (ks : K `<=` S)
  (inner : forall y, patch y -> N (y-a) <= r)
  (outer : forall y, S y -> N (y-a) <= 2*r -> K y)
  (height : forall x, carrier x -> K (p x) -> N (z x) <= b /\ curvature (p x) <= B0*b).
Local Notation ball := (cb a (2*r+b)).
Local Notation big0 := (pos @^-1` ball).
Local Notation chi := (@CharacteristicFunction.value R X patch).
Local Notation law := (@CharacteristicFunction.laws R X patch).
Local Notation test := (@CharacteristicFunction.value R L big0).
Local Notation test0 := (@CharacteristicFunction.laws R L big0).


(** Source for [aer_inward_cut_local]: blueprint eq:in:localdensity.
    Test stationarity with the normal displacement multiplied
    by the square of the cut-off. Estimate the integral on
    the part of the tube over the compact enlargement. *)
Theorem aer_inward_cut_local (b0 : R) :
  (mu ball <= b0%:E)%E ->
  (tau patch <= (cost*u^+2*b0)%:E)%E.
Proof.
move=> mass.
have [high [tensor [dh [_ [_ [integral [stationary [proper smooth]]]]]]]] := geo.
have var := integral.1.
have rp := lt_le_trans (andP range).1 wide.
have [F1 [Y [dp dz value]]] := aer_displacement_field tube.
have [Dw [reg bound]] := @aer_inward_cut_field R n m U S k tube a f df M r profile rp F1 dp.
have cut := @aer_inward_cut_values R n S a f df M r profile rp.
have off x (ux : U x) (out : ~ K (p x)) : w x^+2 *: z x = 0.
  have far : 2*r <= d x.
    rewrite leNgt; apply/negP=> nx.
    exact (out (@outer _ (aer_tube_range tube ux) (ltW nx))).
  have [_ _ low] := cut x.
  by rewrite (low far).1 expr0n /= scale0r.
have ig := aer_weighted_tube_stationarity (aer_tube_open tube) var stationary proper
  (aer_nearest_class_one tube).1 ck ks reg dz off.
pose C0 := (carrier `&` (p @^-1` K))%classic.
have cu : C0 `<=` U by move=> x [[ux _] _].
have pre := @allard_local_compact_preimage R n m U C0 (proper K ck ks) cu.
have keep v (sv : measure_support V v) (hit : patch (F v)) : C0 (pos v).
  have ux := @aer_bundle_support R n m U V var v sv.
  split=> //; apply: (@outer _ (aer_tube_range tube ux.1)).
  by have := @inner _ hit; lra.
have ct := @aer_tube_tilt_continuous R n m S U k tube.
have cw := @aer_tube_weight_continuous R n m S U k tube Xi D curved high tensor dh.
have ma : measure_measurable V big0.
  apply: (borel_regular_borel_measurable var.1 (radon_borel_regular var.1 var.2)).
  exact (borel_function_preimage (continuous_borel_function (@aer_position_continuous R n m U))
    (closed_borel_set (@metric_closed_ball_closed R X _ _))).
have cn := mulr_ge0 (ler0n R 16) (le_trans ler01 (aer_inward_profile_constant profile)).
have nn := mulr_ge0 (@aer_inward_cut_positive R m%:R k B0 (16*M) (ler0n R m)) (sqr_ge0 u).
apply: (@aer_inward_cut_integral R L X V var.1 var.2 F
  (aer_projected_continuous smooth) patch (pos @^-1` C0) bp pre keep
  tilt wt big0 (aer_tube_tilt_nonnegative tube) ct
  (@aer_tube_weight_nonnegative R n m S U Xi D curved) cw ma _ _ _ ig nn mass).
move=> v sv.
have support := @aer_bundle_support R n m U V var v sv.
have ux : U (pos v) := support.1.
have sy := aer_tube_range tube ux.
have [span one none] := cut (pos v).
case: (leP (2*r) (d (pos v)))=> far.
- have out : ~ patch (F v) by move=> hit; have := @inner _ hit; lra.
  have nil := (bound _ (Q v (z (pos v))) ux).2 far.
  rewrite (characteristic_off_set law out) (none far).1 nil expr0n /= !mul0r addr0 mulr0 add0r.
  apply: (mulr_ge0 nn).
  case: (pselect (big0 v))=> mem.
  + by rewrite (characteristic_on_set test0 mem).
  by rewrite (characteristic_off_set test0 mem).
have near := @outer _ sy (ltW far).
have [small0 high0] := @height _ support near.
have mem : big0 v.
  rewrite /preimage /metric_closed_ball /= inner_metric_distanceE -(inner_normN hB (a-pos v)) opprB.
  have le := inner_norm_triangle hB (pos v-F v) (F v-a).
  by rewrite addrA subrK in le; lra.
rewrite (characteristic_on_set test0 mem) mulr1 (value _ ux).
have span0 : 0 <= chi (F v) <= 1 /\ chi (F v) <= w (pos v)^+2.
  case: (pselect (patch (F v)))=> hit.
  - by rewrite (characteristic_on_set law hit) (one (@inner _ hit)) expr1n ler01 lexx.
  by rewrite (characteristic_off_set law hit) ler01 lexx sqr_ge0.
exact (@aer_inward_cut_plane R n m S U k tube Xi D curved mn tensor B0 (16*M) l b r
  bn cn range wide small v (F1 (pos v)) (Dw (pos v)) (chi (F v)) (w (pos v))
  (norm_class_one_differential dp ux) span span0.1 span0.2
  (fun y => (bound _ y ux).1) small0 high0).
Qed.
End InwardCutLocal.
