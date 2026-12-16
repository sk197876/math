(** OpenAI (2026), Theorem 3.1. Failure of the signed estimate gives a contact. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  NonnegativeSumSupport.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  MeasureRestriction TopologicalBorel RealTotalCharacteristicBounds.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactTransfer ContactBorelSource ContactMeasure
  LocalisationBackground LocalisationConclusion ContactVisits ContactRoom
  ContactWeight ContactNodeRoom ContactParameters ContactDomain ContactBorel
  TotalVariation.
From Federer Require Import CompactMetricSubset TopologicalProductMaps
  MeasurePushforward RadonMeasureUP MeasureSupport DaniellIntegralUP
  CompactSupportFunctionUP RadonBorelRegularity BorelRegularMeasureUP
  CompactFiniteMeasurePushforward StructureEuclideanFiniteRadon.
From OpenAI2026aer Require Import ContactNodeMass ContactUniform
  ExcessStartMass ExcessLocal ContactBad ContactThreshold ExcessProtection ExcessPlaced
  MassVariation ContactChart ContactCombination ContactMassOrder ContactPlacement.
From Federer Require Import NormMetricScaleContinuity.
From Federer Require Import EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureScaleIntegral.

From OpenAI2026aer Require Import SignedExcessRates ExcessStartRates ExcessParameters
  ExcessChoice ExcessChartStart InwardSignedWeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section SignedStart.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation Y := (metric_product V [the metricType R of line]).
Local Notation G := (@aer_contact_gaussian R n).
Local Notation S := (@aer_contact_cube R n).
Local Notation Z l := [the metricType R of (@metric_subset R V (S l))].
Local Notation j l := (fun z : Z l => (val z : X)).
Local Notation E := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Local Notation centre := (@aer_contact_midpoint R n).
Local Notation background l d :=
  (@aer_localisation_background R n l d (Z l) (j l)).
Let l := (16*1 : R).
Local Notation z0 := (centre l).
Local Notation J := (j l).
Local Notation vol := (@euclidean_unit_ball_volume R n).
Local Notation B := (@aer_contact_ball_constant R n).
Local Notation M := (@euclidean_lebesgue_measure R n).
Local Notation avg := (@aer_contact_average R n (G l)).
Local Notation measure := (set X -> \bar R).
Local Notation shift := (@aer_contact_placed_weight R n).
Local Notation total := (@aer_contact_total R V).
Local Notation signed := (@aer_contact_combination R V).
Local Notation ball := (@metric_closed_ball R V).


Local Notation laws := (@RealExponential.laws R).
Local Notation rate := (@aer_signed_rate R).
Variables (q0 : nat) (k C : R).
Local Notation scale := ((2:R)^+n).
Local Notation K := (scale*(1+scale* k^+2)).
Local Notation loss a := (2*(64:R)^+n*(scale* a)).

(** Source for [aer_signed_start]: blueprint ex:new-path and
    eq:ex:bottom-density. Fix the density threshold a
    before testing the excess on the unit ball. The
    inverse volume is put in at the time of placement. *)
Theorem aer_signed_start :
    (0 < q0)%N -> 1 <= C ->
    exists T0, 1 < T0 /\ forall T, T0 <= T ->
    let F0 := rate q0 T in
    let eta := E (-(2* F0)) in
    let d := E (-T) in
    let rho := @aer_excess_roof R T F0 in
    let delta := E (-(F0^+2)) in
    0 < rho <= 1 /\
    exists a, [ /\ 0 < a, scale* a <= 1 & scale* a* K <= 1 ] /\
    forall (r q : R) (proj ref var tilt cost : measure)
      (mn : is_measure proj) (rn : is_radon_measure proj)
      (mh : is_measure ref) (rh : is_radon_measure ref) (w0 : X -> line),
    0 < r -> 0 < q ->
    let u := (r^+n)^-1 in
    aer_total_variation (aer_mass_action mn rn mh rh q) var ->
    is_measure tilt -> is_radon_measure tilt ->
    is_measure cost -> is_radon_measure cost ->
    (u%:E * total var tilt cost (ball 0%R (4*1)%R) <= d%:E)%E ->
    @aer_inward_signed_weight R V 0 1 w0 ->
    @aer_excess_split R n proj ref var tilt cost q C (loss a) (r^+n* a) ->
    E (-F0)* d < u* signed proj ref tilt cost tilt q C 0 w0 ->
    let w := shift 0 1 w0 in
    let g := @aer_contact_placed_measure R n 0 1 u in
    let A := @aer_contact_combination R (Z l)
      (g proj) (g ref) (g tilt) (g cost) (g tilt) q C 0 in
    let tau := g (total var tilt cost) in
    let mu := measure_pushforward J tau in
    let nu := background l d tau in
    let U := fun (x : X) (s : R) => A (fun z => G l (x-J z,s)) in
    is_measure tau /\ is_radon_measure tau /\ (tau setT <= d%:E)%E /\
    is_daniell_integral (@compactly_supported_continuous_functions R (Z l)) A /\
    (exists variation, aer_total_variation A variation /\
      forall H, (variation H <= (C+3)%:E * tau H)%E) /\
    exists (h0 : measure) (E0 : set X),
      [ /\ @aer_contact_finite_measure R V h0, is_radon_measure h0,
        ((eta* d)%:E <= h0 E0)%E &
        forall x, E0 x -> exists s v,
        [ /\ @aer_excess_contact R n l mu delta rho w U eta nu x s v,
          mdist z0 x <= 1, avg h0 (x,s) <= (C+3)* delta &
          forall t, s <= t <= 2* rho -> avg mu (x,t) <= delta ] ].
Proof.
move=> qp c1.
destruct (@aer_excess_chart_start R n C c1) as [L [N [c [lp [np [cp start]]]]]].
have [r0 [r1 choose]] := @aer_excess_choice R n k B vol L N c q0 qp
  (@aer_contact_ball_constant_pos R n) (euclidean_unit_ball_volumeE R n).2 cp.
have [t0 [t1 bound]] := @aer_excess_parameters_large R q0 (4+l^+n) qp.
exists (Num.max r0 t0); split; first by rewrite lt_max r1.
move=> T; rewrite ge_max=> /andP[rt tt] F0 eta d rho delta.
have [high _ _ enough _] := bound T tt.
have [ep [rp [small [short [_ [a [ap size price loss0 [low fee]]]]]]]] := choose T rt.
split=> //; exists a; split; first by split.
move=> r q proj ref var tilt cost mn rn mh rh w0 pos qn u tv mt rT mc rc mass
  test separated big.
have vp := exprn_gt0 n pos.
have up : 0 < u by rewrite /u invr_gt0.
have pay : 2* delta <= B*(u*(r^+n* a))* vol by rewrite /u [(_^-1)*_]mulrA mulVf ?gt_eqF // mul1r.
have more := @aer_excess_reserved_mass R T F0 (4+l^+n) enough.
apply: (start T eta d rho (r^+n* a) delta (loss a) (ltW high) ep
  (real_exponential_positive laws _) rp (mulr_gt0 vp ap)
  (real_exponential_positive laws _) loss0 low small short u q proj ref var tilt cost
  mn rn mh rh w0 up qn pay tv mt rT mc rc mass (aer_inward_signed_range test)
  _ _ separated (lt_trans more big)).
- move=> x y; rewrite metric_sym.
  by have := aer_inward_signed_lipschitz test y x; rewrite mulr1.
by move=> x far; exact (aer_inward_signed_zero test (ltW far)).
Qed.
End SignedStart.
