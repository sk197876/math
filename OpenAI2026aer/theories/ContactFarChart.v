(** OpenAI (2026), Proposition 4.3. Apply the bundle
    restriction to the tilt measure in a fixed chart. *)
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
  SelectionChart CompactCoordinates CoordinateGradient ContactFarBundle.
From Federer Require Import MeasureRestriction RadonCompactCoverCountablyMeasurable
  CountablyMeasurableUP BorelRegularMeasureUP RadonMeasureUP.
From Allard Require Import AllardLocalLimitStationary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FarChart.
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

(** Source for [aer_contact_bundle_countable]: blueprint st:measures.
    Lift a compact exhaustion of the open tube to its bundle. *)
Lemma aer_contact_bundle_countable : measure_countably_measurable V setT.
Proof.
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
have [K [O [ck co _ cover]]] := open_set_compact_exhaustion (aer_tube_open tube).
pose C j := pos @^-1` K j.
have cc j : compact (C j) :=
  @allard_local_compact_preimage R n m U (K j) (ck j).1 (ck j).2.
apply: (@radon_compact_cover_countably_measurable R (bundle U) V
  integral.1.1 integral.1.2 C cc)=> x _.
have [j _ oj] := cover (pos x) (set_valP x).
by exists j=> //; exact ((co j).2 _ oj).
Qed.

(** Source for [aer_contact_chart_density]: blueprint st:measures
    and eq:ct:separated-estimate. Use properness on the support
    of the varifold above the compact chart image. *)
Theorem aer_contact_chart_density (g : bundle U -> line) (B : set (bundle U)) :
    (forall x, 0 <= g x) -> continuous g -> borel_set B ->
    let M := coord (cut g B) in
    [ /\ is_measure M, is_borel_regular_measure M, (M setT < +oo)%E,
      is_radon_measure M & forall Z, (M Z <= coord (proj g) Z)%E ].
Proof.
move=> gn cg bb.
have [_ [_ [_ [_ [_ [integral [_ [proper smooth]]]]]]]] := geo.
pose B0 := (carrier `&` (p @^-1` patch))%classic.
have ps : patch `<=` S.
  by move=> _ [x qx <-]; exact (norm_coordinate_backward_membership chart (@qa _ qx)).1.
have bu : B0 `<=` U by move=> x [[ux _] _].
have pre := @allard_local_compact_preimage R n m U B0
  (proper patch (aer_chart_compact_image chart cq qa) ps) bu.
have keep x (sx : measure_support V x) : patch (F x) <-> B0 (pos x).
  split; last by move=> [_ hit].
  by move=> hit; split=> //; exact (@aer_bundle_support R n m U V integral.1 x sx).
apply: (@aer_contact_far_bundle R (bundle U) V integral.1.1 integral.1.2
  g gn cg (pos @^-1` B0) pre X m F phi patch aer_contact_bundle_countable
  keep _ B bb).
have [q [cq0 eqn]] := aer_compact_coordinates chart cq qa.
have cf : continuous F := aer_projected_continuous smooth.
exists (q \o F); split.
- by move=> x; exact (@continuous_comp (bundle U) X Y F q x (cf x) (cq0 _)).
by move=> x hx; exact (eqn _ hx).
Qed.

(** Source for [aer_contact_chart_energy_laws]: blueprint
    eq:ct:separated-estimate. The full tilt, curvature
    charge and restricted tilt are finite Radon measures.
    The order of the two tilt measures holds on every set. *)
Theorem aer_contact_chart_energy_laws (B : set (bundle U)) :
    borel_set B ->
    let M := coord (proj tilt) in let L := coord (proj ref) in
    let H0 := coord (cut tilt B) in
    (is_measure M /\ is_radon_measure M /\ (M setT < +oo)%E) /\
    (is_measure L /\ is_radon_measure L /\ (L setT < +oo)%E) /\
    (is_measure H0 /\ is_radon_measure H0 /\ (H0 setT < +oo)%E) /\
    forall Z, (H0 Z <= M Z)%E.
Proof.
move=> bb.
have [high [tensor [dh _]]] := geo.
have tn := aer_tube_tilt_nonnegative tube.
have ct := @aer_tube_tilt_continuous R n m S U k tube.
have rn := @aer_tube_weight_nonnegative R n m S U Xi D curved.
have cr := @aer_tube_weight_continuous R n m S U k tube Xi D curved high tensor dh.
have whole g : cut g setT = proj g.
  by apply: funext=> Z; rewrite /measure_pushforward /measure_restrict setTI.
have tm := @aer_contact_chart_density tilt setT tn ct (open_borel_set openT).
have lm := @aer_contact_chart_density ref setT rn cr (open_borel_set openT).
rewrite !whole in tm lm.
have [mt _ ft rt _] := tm.
have [ml _ fl rl _] := lm.
have [mf _ ff rf dom] := @aer_contact_chart_density tilt B tn ct bb.
exact (conj (conj mt (conj rt ft)) (conj (conj ml (conj rl fl))
  (conj (conj mf (conj rf ff)) dom))).
Qed.
End FarChart.
