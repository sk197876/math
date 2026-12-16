(** OpenAI (2026), Proposition 4.3. Apply the bundle
    restriction to the fixed list of heights. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FarHeight.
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
Local Notation patch := (psi @` Q).
Local Notation carrier := (U `&` measure_support weight).
Local Notation pos := (fun x : bundle U => pt (set_val x)).
Local Notation cut g B := (measure_pushforward F
  (measure_restrict (measure_with_density V (real_total_integrand g)) B)).

Variables (j : nat) (W1 Z : set X) (Z0 : E -> Hom E (R_n R j))
  (DZ : E -> Hom E (Hom E (R_n R j))) (C0 : R).
Hypothesis frame : aer_selection_frame S curved W1 Z0 DZ C0 Z.
Variables (q : nat) (qp : (0 < q)%N) (a : 'I_q -> R_n R j) (t : R).
Local Notation H0 := (inner_metric_space (@euclidean_inner_productP R j)).
Local Notation g := (aer_height_coordinates S Z0).
Local Notation dist x := (aer_list_distance qp a (g x)).
Local Notation pull := (aer_chart_lift phi psi Q).

(** Source for [aer_contact_far_set]: blueprint eq:ct:separated-estimate.
    The list and the threshold are fixed throughout the descent. *)
Definition aer_contact_far_set : set (bundle U) :=
  [set z | t < dist (pos z)].
Local Notation far := aer_contact_far_set.

(** Source for [aer_contact_far_measure]: blueprint eq:ct:separated-estimate.
    First restrict the tilt to the far part of the bundle.
    Both projections then use the same maps as the full tilt. *)
Definition aer_contact_far_measure := coord (cut tilt far).
Local Notation G := aer_contact_far_measure.

(** Source for [aer_contact_far_height_borel]: blueprint
    eq:ct:separated-estimate. The height coordinates are
    continuous at every point of the open tube. *)
Lemma aer_contact_far_height_borel : borel_set far.
Proof.
have [_ cg] := aer_selection_coordinates tube geo frame.
apply: (@aer_contact_far_borel R j q qp a t (bundle U) (fun z => g (pos z)))=> z.
exact (@continuous_comp (bundle U) X H0 pos g z
  (@aer_position_continuous R n m U z) (cg (pos z) (set_valP z))).
Qed.

(** Source for [aer_contact_far_height_laws]: blueprint
    eq:ct:separated-estimate. The far measure is dominated by
    the full tilt without a factor depending on the list. *)
Theorem aer_contact_far_height_laws :
    let M := coord (proj tilt) in let L := coord (proj ref) in
    (is_measure M /\ is_radon_measure M /\ (M setT < +oo)%E) /\
    (is_measure L /\ is_radon_measure L /\ (L setT < +oo)%E) /\
    (is_measure G /\ is_radon_measure G /\ (G setT < +oo)%E) /\
    forall B, (G B <= M B)%E.
Proof.
exact (@aer_contact_chart_energy_laws R n m k S U tube Xi D curved V P
  W A Q phi psi geo chart cq qa far aer_contact_far_height_borel).
Qed.

(** Source for [aer_contact_far_height_test]: blueprint
    eq:ct:separated-estimate. A continuous weight on the
    coordinate space need only be bounded on the patch. *)
Theorem aer_contact_far_height_test (f : Y -> line) :
    continuous f ->
    is_measure_integral V (real_total_integrand
      (fun z => pull f (F z) * @CharacteristicFunction.value R (bundle U) far z
        * tilt z)) (radon_value G f)%:E.
Proof.
move=> cf.
have [_ [_ [_ [_ [_ [integral [_ [proper smooth]]]]]]]] := geo.
pose B0 := (carrier `&` (p @^-1` patch))%classic.
have ps : patch `<=` S.
  by move=> _ [x qx <-]; exact (norm_coordinate_backward_membership chart (@qa _ qx)).1.
have bu : B0 `<=` U by move=> x [[ux _] _].
have pre := @allard_local_compact_preimage R n m U B0
  (proper patch (aer_chart_compact_image chart cq qa) ps) bu.
have keep z (sz : measure_support V z) (hit : patch (F z)) : B0 (pos z).
  exact (conj (@aer_bundle_support R n m U V integral.1 z sz) hit).
exact (@aer_contact_far_test R m n S W A Q phi psi chart cq qa
  (bundle U) V integral.1.1 integral.1.2 F (aer_projected_continuous smooth)
  tilt (aer_tube_tilt_nonnegative tube) (@aer_tube_tilt_continuous R n m S U k tube)
  far aer_contact_far_height_borel (pos @^-1` B0) f pre keep cf).
Qed.

(** Source for [aer_contact_far_zero]: blueprint ct:separated,
    following eq:ct:bottom-sup. The order here is non-strict
    because the cut defining the far measure is strict. *)
Theorem aer_contact_far_zero (B : set Y) :
    (forall x, carrier x -> patch (p x) -> B (phi (p x)) -> dist x <= t) ->
    G B = 0%E.
Proof.
move=> close.
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
change (measure_with_density V (real_total_integrand tilt)
  (far `&` (F @^-1` (patch `&` (phi @^-1` B)))) = 0%E).
apply: (measure_density_null_set integral.1.1
  (measure_with_density_laws V (real_total_integrand tilt))).
apply: (measure_null_subset integral.1.1 _
  (radon_support_complement_null integral.1.1 integral.1.2)).
move=> z [gt [pz bz]] sz.
have le := close (pos z) (@aer_bundle_support R n m U V integral.1 z sz) pz bz.
by move: gt; rewrite /far /= ltNge le.
Qed.

(** Source for [aer_contact_far_weight_zero]: blueprint
    eq:ct:group-budget-sum. A weight supported where every
    height stays near the list incurs no far tilt. *)
Theorem aer_contact_far_weight_zero (B : set Y) (f : Y -> line) :
    compact B -> continuous f -> (forall y, 0 <= f y <= 1) ->
    (forall y, ~ B y -> f y = 0) ->
    (forall x, carrier x -> patch (p x) -> B (phi (p x)) -> dist x <= t) ->
    radon_value G f = 0.
Proof.
move=> cb cf bounds off height.
have [_ [_ [[mg [rg _]] _]]] := aer_contact_far_height_laws.
have kf : @compactly_supported_continuous_functions R Y f.
  split=> //; exact (@real_function_compact_support_in_closed_set R Y f B cb
    (compact_closed (radon_hausdorff rg) cb) off).
have low := radon_value_nonnegative mg rg kf (fun y => (andP (bounds y)).1).
have high := @radon_value_le_measure R Y G mg rg f B 1 kf
  (radon_compact_measurable mg rg cb) ler01
  (fun y => (andP (bounds y)).2) (fun y out => ltac:(by rewrite (off y out))).
rewrite (@aer_contact_far_zero B height) mule0 lee_fin in high.
by apply/eqP; rewrite eq_le high low.
Qed.
End FarHeight.
