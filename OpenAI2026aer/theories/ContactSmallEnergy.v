(** OpenAI (2026), proof of Proposition 4.3.
    The two energy bounds needed at a small node. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart CompactCoordinates CoordinateGradient ContactFarBundle
  SelectionMeasure ChartPullback HeightCoordinates NormalList ContactFarOpen
  ContactFarIntegral ContactFarChart.
From Federer Require Import MeasureRestriction RadonCompactCoverCountablyMeasurable
  CountablyMeasurableUP BorelRegularMeasureUP RadonMeasureUP.
From Allard Require Import AllardLocalLimitStationary AllardRadonMeasures
  AllardWeakTopology.
From Federer Require Import MeasureDensityUP MeasureDensityNullSets MeasureBasic
  MeasureAlmostBasic RadonSupport RadonCompactScalarIntegral
  RadonBorelRegularity CompactSupportFunctionUP.
From Federer Require Import CoveringFamilyUP MeasureBinaryAddition.
From OpenAI2026aer Require Import ContactFarHeight ContactSmallRoom
  ContactCombination TotalVariation ChartVariation InwardSignedWeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmallEnergy.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Variable k : R.
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H) (curved : bool)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D curved).
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A).
Local Notation area := (psi @` Q).
Local Notation carrier := (U `&` measure_support weight).
Local Notation pos := (fun x : bundle U => pt (set_val x)).
Local Notation cut g B := (measure_pushforward F
  (measure_restrict (measure_with_density V (real_total_integrand g)) B)).

Local Notation nu := (measure_pushforward p weight).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation total rho := (@aer_contact_total R Y rho (coord (proj tilt)) (coord (proj ref))).
Variables (x : Y) (r : R).
Local Notation big0 := (cb x (4*r)).
Local Notation D0 := (ob x (2*r)).
Local Notation K := (cb x (3*r/2)).
Hypotheses (rp : 0 < r) (room : big0 `<=` Q).

(** Source for [aer_contact_small_energy]: blueprint
    eq:ct:group-budget. Drop the whole variation term before
    dividing the carrier into groups. *)
Lemma aer_contact_small_energy (rho : set Y -> \bar R) (q : nat) (u : R) :
    aer_chart_variation S V Q phi psi q rho ->
    (total rho big0 <= u%:E)%E ->
    (proj tilt (psi @` K) + proj ref (psi @` K) <= u%:E)%E.
Proof.
move=> [mn [rn [mh [rh var]]]] cost.
have mv := aer_total_measure var.
have [mt _] := aer_selection_energy tube geo.
have [_ _ kd db _] := @aer_contact_small_room R m x r rp.
have sub : psi @` K `<=` psi @` big0.
  by move=> _ [y ky <-]; exists y=> //; exact (db _ (kd _ ky)).
apply: (le_trans (measure_mono mt sub)).
apply: le_trans cost.
rewrite /aer_contact_total !(aer_compact_coordinate_mass chart qa)
  (setIidr room) -addeA.
have lift := leeD (measure_nonnegative mv big0)
  (lexx (proj tilt (psi @` big0) + proj ref (psi @` big0))%E).
by rewrite add0e in lift.
Qed.

Variables (j : nat) (W1 Z : set X) (Z0 : E -> Hom E (R_n R j))
  (DZ : E -> Hom E (Hom E (R_n R j))) (C0 : R).
Hypothesis frame : aer_selection_frame S curved W1 Z0 DZ C0 Z.
Variables (q : nat) (qp : (0 < q)%N) (a : 'I_q -> R_n R j) (t : R).
Local Notation H0 := (inner_metric_space (@euclidean_inner_productP R j)).
Local Notation g := (aer_height_coordinates S Z0).
Local Notation dist x := (aer_list_distance qp a (g x)).
Local Notation pull := (aer_chart_lift phi psi Q).

Local Notation far := (@aer_contact_far_measure R n m k S U tube V
  Q phi psi j Z0 q qp a t).

(** Source for [aer_contact_small_far]: blueprint
    eq:ct:bottom-sup. The zero contribution is needed only
    for the original weight. Its support may meet the boundary
    of the smaller ball. *)
Lemma aer_contact_small_far (w : Y -> R) (s : R) :
    s <= t -> (forall y, 0 <= w y <= 1) ->
    (forall y z, `|w y-w z|*r <= mdist y z) ->
    (forall y, r < mdist x y -> w y = 0) ->
    (forall z, carrier z -> (psi @` D0) (p z) -> dist z <= s) ->
    radon_value far w = 0.
Proof.
move=> st span lip off height.
have cw : continuous (w : Y -> line).
  apply: (@aer_inward_lipschitz_continuous R Y w r 1 rp ltr01).
  by move=> y z; rewrite mul1r.
apply: (@aer_contact_far_weight_zero R n m k S U tube Xi D curved V P
  W A Q phi psi geo chart cq qa j W1 Z Z0 DZ C0 frame q qp a t (cb x r) w
  (@euclidean_closed_metric_ball_compact R m x r) cw span).
- move=> y out; apply: off; rewrite ltNge.
  by apply/negP=> hit; exact (out hit).
move=> z cz [y qy eqn] near; apply: (le_trans _ st); apply: (height _ cz).
exists y=> //.
rewrite -eqn (norm_coordinate_cancel chart (@qa _ qy)) in near.
by apply: (le_lt_trans near); move: rp; lra.
Qed.
End SmallEnergy.
