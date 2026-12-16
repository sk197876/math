(** OpenAI (2026), proof of Proposition 4.3.
    The two groups in the original chart of the small node. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmallLocal.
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

(** Source for [aer_contact_small_coordinates]: blueprint
    ct:separated, after eq:ct:bottom-sup. Use the open base
    of radius twice the node radius. *)
Theorem aer_contact_small_coordinates :
    [ /\ open B, psi @` D0 = base,
      is_norm_coordinate_system GN GT base B D0 phi psi 2%N,
      K `<=` Q & psi @` K `<=` base ].
Proof.
have [_ _ kd db _] := @aer_contact_small_room R m x r rp.
have da := subset_trans db (subset_trans room qa).
have [op eqn sys] := @aer_contact_group_coordinates R n m S W A phi psi chart
  D0 (@metric_open_ball_open R Y _ _) da.
split=> //; first exact (subset_trans kd (subset_trans db room)).
rewrite -eqn; by move=> _ [y ky <-]; exists y=> //; exact (kd _ ky).
Qed.

(** Source for [aer_contact_small_domain]: blueprint
    ct:separated, after eq:ct:bottom-sup. The restrictions
    are proper on the new base and exhaust the support. *)
Theorem aer_contact_small_domain :
    @aer_contact_group_patch R n m S U B V O.
Proof.
have [op eqn _ _ _] := aer_contact_small_coordinates.
have [_ cg] := aer_selection_coordinates tube geo frame.
apply: (@aer_contact_group_domain R n m S U B k tube op V Xi D curved P geo
  d q a label s g sp sep cg qp).
move=> z cz bz; apply: (@close z cz).
by rewrite eqn; exact (conj (aer_tube_range tube cz.1) bz).
Qed.

(** Source for [aer_contact_small_majorities]: blueprint
    ct:separated, before eq:ct:group-budget. The majority list
    is matched directly to the fixed list. *)
Theorem aer_contact_small_majorities y b :
    mdist x y <= r ->
    (Ha (cell y `&` [set z | count b z <> ((num b)%:R)%:E]) <=
      delta%:E * Ha (cell y))%E.
Proof.
move=> ny.
have [v [e [f [good matchv short]]]] := @local0 y ny.
have [op _ _ _ sub] := aer_contact_small_coordinates.
have [lp _ _ _ wide] := @aer_contact_small_room R m x r rp.
have inside : cell y `<=` B.
  move=> _ [u hu <-]; apply: ((@sub (psi u) _).2); exists u=> //.
  by apply: (wide y ny); apply: (le_trans (ltW hu)); rewrite /l; lra.
have [_ cg] := aer_selection_coordinates tube geo frame.
have mh := @hausdorff_measure_is_measure R X m.
have first := @aer_contact_group_majority R n m S U B k tube op V Xi D curved P geo
  d q a label s g sp sep cg Ha (cell y) v e f delta mh inside good matchv short.
apply: (le_trans _ first); apply: (measure_mono mh)=> z [hit bad].
by split=> // all; exact (bad (all b)).
Qed.
End SmallLocal.
