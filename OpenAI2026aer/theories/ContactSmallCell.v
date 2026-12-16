(** OpenAI (2026), proof of Proposition 4.3.
    Return the two estimates to the original chart. *)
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
From OpenAI2026aer Require Import ContactGroupDomain ContactGroupCoordinates
  SeparationRestriction SeparationCount SeparationGroups ConfigurationFibre
  DensityCount ListMatching.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  EuclideanLebesgueDimensions EuclideanBallVolume CompactSupportFunctionUP.
From OpenAI2026aer Require Import ContactGroupCell ContactSmallLocal
  ContactSignedCentre InwardSignedWeight InwardCellCharts
  DilationMetric InwardSelection SelectionMeasure SelectionLaws SignedExcessRates
  ChartRestriction.
From OpenAI2026aer Require Import ContactCellLaw.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmallCell.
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
Variables (d : nat) (W1 Z : set X) (Z0 : E -> Hom E (R_n R d))
  (DZ : E -> Hom E (Hom E (R_n R d))) (J0 : R).
Hypothesis frame : aer_selection_frame S curved W1 Z0 DZ J0 Z.
Variables (q : nat) (qp : (0 < q)%N) (a : 'I_q -> R_n R d) (t : R).
Local Notation H0 := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation g := (aer_height_coordinates S Z0).
Local Notation dist x := (aer_list_distance qp a (g x)).
Local Notation pull := (aer_chart_lift phi psi Q).

Local Notation far := (@aer_contact_far_measure R n m k S U tube V
  Q phi psi d Z0 q qp a t).
Local Notation Ha := (@hausdorff_measure R X m).
Variables (label : 'I_q -> bool) (s delta : R).
Let l := r/64.
Local Notation B := (W `&` (phi @^-1` D0)).
Local Notation base := (S `&` B).
Local Notation point0 := (point base).
Local Notation O := (@aer_group_domain R n U p d q a label s B g).
Local Notation V0 b := (@allard_local_open_restrict R n m U (O b) V).
Local Notation num b := (@aer_group_count q label b).
Local Notation count b := (@aer_density_count R n m (O b) (V0 b) point0 P).
Local Notation cell y := (psi @` (ob y l)).
Local Notation maj := (@aer_majority_configuration R n m U V p P d q g Ha).
Local Notation near := (forall w, carrier w -> (psi @` D0) (p w) -> dist w <= s).
Local Notation many := (forall y, mdist x y <= r ->
  exists (v : 'I_q -> R_n R d) (e f : R),
    [ /\ maj (cell y) v e delta, aer_matches v a f & e+f <= s ]).
Hypotheses (sp : 0 < s) (sep : @aer_separated_groups R d q a label s)
  (close : near) (local0 : many).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Variables (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Hypotheses (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).
Variables (A0 L0 L1 t0 r0 : R).
Hypotheses (large : 5* l <= r0) (rl : r0 <= L0)
  (bounds : aer_base_metric_bounds A M0 Q r0 A0 L0)
  (law : aer_patch_count_law n m k A0 L0 L1 t0)
  (ap : 0 < A0) (ln : 0 <= L1).
Variables (j : nat) (k1 kappa C t1 h zmax p0 : R).
Local Notation family := (@aer_contact_cell_family R n m k S A Q phi psi M0 C0
  curved j q k1 kappa C t1 h zmax p0).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation rate := (@aer_signed_rate R).
Local Notation loss := (@aer_inward_scalar_constant R m k A0 L1).
Local Notation c := (loss*(1+q%:R)).
Local Notation low := (A0^-1*euclidean_unit_ball_volume R m).
Local Notation bound e := ((5:R)^+m*(A0*(2*(L1*e)))).
Local Notation tau A := ((proj tilt A + proj ref A)%E).
Hypotheses (surface : @is_euclidean_submanifold R n m j S)
  (reg : norm_class GT GN A psi j) (parent : r <= p0) (cells : family)
  (radial : NT x+r <= zmax) (short : delta <= 1/2)
  (height : forall z, carrier z -> (psi @` D0) (p z) -> N (z-p z) <= h).
Local Notation action := (@aer_contact_combination R Y (coord nu) (coord Ha)
  (coord (proj tilt)) (coord (proj ref)) far q%:R C).

(** Source for [aer_contact_small_cell]: blueprint
    eq:ct:group-budget-sum. Use the same physical cell for
    the two restricted charts. The majority count is known
    on the concentric ball of one mesh radius. *)
Theorem aer_contact_small_cell (y : Y) (u v eta : R) (w : Y -> R) :
    mdist x y <= r -> 0 <= u -> u/ l^+m <= t0 ->
    2*bound (u/ l^+m) < low -> (tau (psi @` K) <= u%:E)%E ->
    t1 <= v -> (1+c)*u <= exp0 (-v)* l^+m ->
    (k1 = 0 \/ p0+h <= exp0 (-(kappa*v))) ->
    (forall q1, (0 < q1 < q)%N -> exp0 (-rate q1 v) <= eta) ->
    aer_inward_signed_weight y l w ->
    (forall z, 3* l/4 <= mdist y z -> w z = 0) ->
    action 0 w <= 4*(eta*(exp0 (-v)* l^+m)).
Proof.
move=> ny un ut gap high start price physical rate0 test edge.
have [lp margin kd db wide] := @aer_contact_small_room R m x r rp.
have ck := @euclidean_closed_metric_ball_compact R m x (3*r/2).
have od := @metric_open_ball_open R Y x (2*r).
have da := subset_trans db (subset_trans room qa).
have [op eqn sys0 kq kb] := @aer_contact_small_coordinates R n m S W A Q phi psi
  chart qa x r rp room.
have groups := @aer_contact_small_domain R n m k S U tube Xi D curved V P
  W A Q phi psi geo chart qa x r rp room d W1 Z Z0 DZ J0 frame q qp a label s
  sp sep close.
have many0 b := @aer_contact_small_majorities R n m k S U tube Xi D curved V P
  W A Q phi psi geo chart qa x r rp room d W1 Z Z0 DZ J0 frame q a label s delta
  sp sep local0 y b ny.
have [cm1 dc1 dm1] := @aer_contact_group_derivatives R n m S W A phi psi M0 C0
  chart cm dc dm D0 od da.
have metric := @aer_contact_group_metric R n m A Q M0 D0 da K r0 A0 L0 bounds kq.
have reg1 := @aer_contact_group_regular R n m A psi D0 od da j reg.
have signed := @cells B x r op da kq kd eqn.
have cap : l <= p0.
  apply: (le_trans _ parent); apply: (le_trans _ margin).
  exact (ler_peMl (ltW lp) (ltac:(by rewrite ler1n) : (1:R) <= 5)).
have size := @aer_contact_small_radial R m x r y zmax radial ny.
have out := @aer_contact_small_lift_room R m x r rp y w ny test.
have sum := @aer_group_count_sum q label true.
have proper := @aer_group_count_range R d q a label s sep.
exact (@aer_contact_group_cell R n m S U B k tube op V Xi D curved P geo O groups
  W A Q phi psi M0 C0 chart cq qa cm dc dm K ck kq kb (fun b => num b)
  D0 sys0 kd cm1 dc1 dm1 A0 L0 L1 t0 r0 l large rl metric law ap lp ln
  j q k1 kappa C t1 h zmax p0 (aer_open_submanifold surface op) reg1 cap
  signed sum proper far y delta u v eta w (wide y ny)
  size short un ut gap high many0 height start price physical rate0 test edge out).
Qed.
End SmallCell.
