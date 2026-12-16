(** OpenAI (2026), Lemma 5.1. The exceptional set on the physical chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP FiniteSignedRealIntegral MeasureIntegralUniqueness
  RadonCompactScalarIntegral CompactSupportFunctionUP.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerNormInequalities RealNormUP NormMetric InnerNormTopologyAdapters
  NormClassZeroTopology NormDifferentialUP NormClassOneUP NormRegularity
  HilbertFormCompactness MetricClosedBalls EuclideanClosedBallCompact CoveringFamilyUP
  MeasureScaleIntegral MeasureRestriction MeasurePushforward RestrictedIntegralIdentity
  RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel
  NormCoordinateSystemUP TensorUP Hom MeasureSubsetIntegral RealMetricBackground
  RealSubsetIntegralGraph.
From OpenAI2026aer Require Import BaseDilation DilationBall CoordinateGradient MassVariation
  VariationOpen ScalarSelection ScalarScale RealIntegrals CompactCoordinates.
From Federer Require Import PushforwardMeasurableSets BorelFunctionUP BorelFunctionBasic.

From Federer Require Import EuclideanLebesgueDimensions HausdorffMeasure
  BorelFamilyBasic.
From OpenAI2026aer Require Import ContactMassOrder ContactCombination
  ExcessProjection ExcessHull ExcessCharge.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessChartSplit.
Variables (R : realType) (n m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation GN := (inner_norm_real_norm hB).
Variables (S W : set X) (A P : set Y) (phi : E -> T) (psi : T -> E).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cp : compact P) (pa : P `<=` A).
Variables (N D L : set X -> \bar R) (rho : set Y -> \bar R).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation patch := (psi @` P).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r patch)).
Local Notation tilt := (coord D).
Local Notation cost := (coord L).
Local Notation tau := (@aer_contact_total R Y rho tilt cost).
Local Notation M := ((2:R)^+m).
Variables (q : nat) (a K C h : R).
Hypotheses (mn : is_measure (coord N)) (rn : is_radon_measure (coord N))
  (mh : is_measure (coord Ha)) (rh : is_radon_measure (coord Ha))
  (mr : is_measure rho) (rr : is_radon_measure rho)
  (mp : is_measure tilt) (rp : is_radon_measure tilt)
  (mq : is_measure cost) (rq : is_radon_measure cost)
  (order : @aer_contact_mass_order R Y (coord N) (coord Ha) rho q%:R)
  (volume : forall Z, Z `<=` P -> (vol Z <= M%:E * coord Ha Z)%E).

(** Source for [aer_excess_chart_split]: blueprint ex:bottom.
    Transfer both exceptions to the compact parameter set.
    The second inequality holds on arbitrary Borel subsets
    of the complement, including the region outside P. *)
Theorem aer_excess_chart_split (S1 S2 : set X) :
    0 < a -> M*a <= 1 -> (M*a)*K <= 1 ->
    borel_set S1 -> S1 `<=` patch -> borel_set S2 -> S2 `<=` patch ->
    (forall Z : set X, borel_set Z -> Z `<=` S1 ->
      (q.+1%:R%:E * Ha Z <= N Z + K%:E * (D Z + L Z))%E) ->
    aer_excess_exceptional Ha D (M*a) S2 ->
    (forall Z : set X, borel_set Z -> Z `<=` patch `\` (S1 `|` S2) ->
      ((2:R)%:E * N Z <= (2*q%:R)%:E * Ha Z + (1+h)%:E * D Z + C%:E * L Z)%E) ->
    exists E0 : set Y, [ /\ borel_set E0, E0 `<=` P,
      (forall Z, Z `<=` E0 -> (a%:E * vol Z <= tau Z)%E) &
      forall Z : set Y, borel_set Z -> Z `<=` ~` E0 ->
        ((2:R)%:E * coord N Z <= (2*q%:R)%:E * coord Ha Z +
          (1+h)%:E * tilt Z + C%:E * cost Z)%E ].
Proof.
move=> ap small scale b1 s1 b2 s2 high pay good.
pose A1 := P `&` (psi @^-1` S1).
pose A2 := P `&` (psi @^-1` S2).
have ba := aer_excess_preimage_borel chart cp pa b1.
have bb := aer_excess_preimage_borel chart cp pa b2.
have bound : 0 <= M*a <= 1.
  by apply/andP; split=> //; exact (mulr_ge0 (exprn_ge0 _ (ler0n R 2)) (ltW ap)).
have count Z (bz : borel_set Z) (za : Z `<=` A1) :
    (q.+1%:R%:E * coord Ha Z <= coord N Z + K%:E*(tilt Z+cost Z))%E.
  rewrite !(aer_compact_coordinate_mass chart pa).
  by apply: (high _ (aer_excess_image chart cp pa bz))=> _ [x [_ zx] <-]; exact (za _ zx).2.
have exc : aer_excess_exceptional (coord Ha) tilt (M*a) A2.
  move=> Z bz za; rewrite !(aer_compact_coordinate_mass chart pa).
  by apply: (pay _ (aer_excess_image chart cp pa bz))=> _ [x [_ zx] <-]; exact (za _ zx).2.
have total := @aer_excess_charge R Y (coord N) (coord Ha) rho tilt cost q (M*a) K P
  mn rn mh rh mr rr mp rp mq rq order cp A1 A2 ba (@subIsetl _ _ _) bb
  bound scale count exc.
have incl : A1 `|` A2 `<=` P by move=> x [[px _]|[px _]].
exists (A1 `|` A2); split=> //.
- exact (borel_family_binary_union (borel_sets_family Y) ba bb).
- move=> Z sub; apply: (le_trans _ (total _ sub)).
  have an : (0 <= a%:E)%E by rewrite lee_fin; exact: ltW ap.
  have le := lee_wpmul2l an (@volume _ (subset_trans sub incl)).
  by rewrite muleA -EFinM [a*M]mulrC in le.
move=> Z bz out; rewrite !(aer_compact_coordinate_mass chart pa).
apply: (good _ (aer_excess_image chart cp pa bz))=> _ [x [px zx] <-].
split; first by exists x.
case=> sx; apply: (out _ zx); [by left|by right].
Qed.
End ExcessChartSplit.
