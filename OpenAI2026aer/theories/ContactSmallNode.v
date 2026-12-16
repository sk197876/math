(** OpenAI (2026), proof of Proposition 4.3.
    The signed estimate on all small nodes, including bottom contacts. *)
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
From OpenAI2026aer Require Import SeparationScale ContactSmallThreshold
  ContactSmallTest ContactSmallEnergy ContactSmallCell.
From OpenAI2026aer Require Import ContactCellLaw.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmallNode.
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
Local Notation L := (@RealExponential.logarithm R).
Local Notation b := (@aer_separation_scale R q.-1).
Local Notation eta v := (exp0 (-((L v)^+3))).
Local Notation A1 := (@aer_contact_small_loss R m (1+c)).
Variables (rho : set Y -> \bar R) (D1 v : R).
Local Notation scales := (@aer_contact_small_scales R m q A0 L1 t0 t1 D1 (1+c) v).
Hypotheses (var : aer_chart_variation S V Q phi psi q rho)
  (ready : scales) (st : s <= t) (kn : 0 <= kappa)
  (physical : k1 = 0 \/ p0+h <= exp0 (-(kappa*v))).

(** Source for [aer_contact_small_node]: blueprint
    eq:ct:bottom-sup through eq:ct:child-parameter. Work in the
    physical chart and allow any upper bound u for the node
    energy. The dimensional cost includes the cover, the
    normalisation of each weight and both groups. *)
Theorem aer_contact_small_node (u c0 : R) (w : Y -> R) :
    0 <= u -> (total rho big0 <= u%:E)%E ->
    u <= D1*r^+m*exp0 (-(2*b v)) ->
    (forall y, 0 <= w y <= 1) ->
    (forall y z, `|w y-w z|*r <= mdist y z) ->
    (forall y, r < mdist x y -> w y = 0) ->
    action c0 w <= A1 * eta v * (u+exp0 (-v)*r^+m).
Proof.
move=> un cost small0 span lip off.
have [ut gap [t2 [/andP[start up] price cap rate0]]] := @ready r u rp un small0.
have tight := @aer_contact_small_physical R k1 kappa h p0 p0 t2 v kn (lexx _) up physical.
have energy := @aer_contact_small_energy R n m k S U tube Xi D curved V P
  W A Q phi psi geo chart qa x r rp room rho q u var cost.
have zero := @aer_contact_small_far R n m k S U tube Xi D curved V P
  W A Q phi psi geo chart cq qa x r rp d W1 Z Z0 DZ J0 frame q qp a t
  w s st span lip off close.
have [mn [rn [mh [rh _]]]] := var.
have [[mp [rr _]] [[mq [rq _]] _]] := @aer_contact_far_height_laws R n m
  k S U tube Xi D curved V P W A Q phi psi geo chart cq qa d W1 Z Z0 DZ J0
  frame q qp a t.
have en : 0 <= eta v := ltW (real_exponential_positive (@RealExponential.laws R) _).
apply: (@aer_contact_small_test R m (coord nu) (coord Ha) (coord (proj tilt))
  (coord (proj ref)) far q%:R C c0 mn rn mh rh mp rr mq rq x r w t2 (1+c)
  (eta v) (u+exp0 (-v)*r^+m) rp en cap span lip off zero).
move=> y f ny test edge.
exact (@aer_contact_small_cell R n m k S U tube Xi D curved V P W A Q phi psi
  geo chart cq qa x r rp room d W1 Z Z0 DZ J0 frame q qp a t label s delta sp
  sep close local0 M0 C0 cm dc dm A0 L0 L1 t0 r0 large rl bounds law ap ln
  j k1 kappa C t1 h zmax p0 surface reg parent cells radial short height
  y u t2 (eta v) f ny un ut gap energy start price tight rate0 test edge).
Qed.

(** Source for [aer_contact_small_node_budget]: blueprint
    eq:ct:group-budget-sum. Use the actual mass of the
    original controlling measure in the conclusion. *)
Corollary aer_contact_small_node_budget (c0 : R) (w : Y -> R) :
    (total rho big0 <= (D1*r^+m*exp0 (-(2*b v)))%:E)%E ->
    (forall y, 0 <= w y <= 1) ->
    (forall y z, `|w y-w z|*r <= mdist y z) ->
    (forall y, r < mdist x y -> w y = 0) ->
    action c0 w <= A1 * eta v * (fine (total rho big0)+exp0 (-v)*r^+m).
Proof.
move=> size.
have [mn [rn [mh [rh tv]]]] := var.
have [[mp _] [[mq _] _]] := @aer_contact_far_height_laws R n m
  k S U tube Xi D curved V P W A Q phi psi geo chart cq qa d W1 Z Z0 DZ J0
  frame q qp a t.
have mt := aer_contact_total_measure (aer_total_measure tv) mp mq.
have nn := measure_nonnegative mt big0.
have fin : total rho big0 \is a fin_num.
  by rewrite (ge0_fin_numE nn); exact (le_lt_trans size (ltry _)).
apply: (@aer_contact_small_node _ c0 w (fine_ge0 nn)).
- by rewrite (fineK fin).
by rewrite -lee_fin (fineK fin).
Qed.
End SmallNode.
