(** OpenAI (2026), Lemma 5.1. The uniform estimate on bottom contacts. *)
From mathcomp Require Import finmap.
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
  ContactRoom ContactGaussianComparison ContactThreshold.
From Federer Require Import CountablyClosedFamilyUP CenteredBallCoverUP
  FiniteCoverMeasureBounds.
From OpenAI2026aer Require Import ContactCover ContactBad ContactPacking.

From Federer Require Import RealSubsetIntegralGraph RestrictedIntegralIdentity
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP
  CharacteristicFunctionUP CharacteristicFunctionSealed.
From OpenAI2026aer Require Import ContactIntegrals ContactFarRadon.

From Federer Require Import EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanClosedBallVolume EuclideanLebesgueCompactInner RadonCompactApproximation
  RadonApproximationBounds CompactNormDomainRadius MetricOpenShrinking
  BorelFamilyBasic.

From OpenAI2026aer Require Import ExcessResidual ExcessBin ExcessCore ExcessVacancy
  ExcessCoreBalls ExcessCoreRate.

From Federer Require Import MeasureSplit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessBottom.
Variable R : realType.
Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation ball := (@metric_closed_ball R V).
Variable l : R.
Local Notation K := (@aer_contact_gaussian R n l).
Local Notation measure := (set X -> \bar R).
Local Notation F := (@aer_contact_average R n K).
Local Notation cube := (@aer_contact_cube R n l).
Local Notation room := (@aer_contact_room R n l).
Local Notation cell := (@aer_contact_cell R n l).
Local Notation P := (@aer_contact_packing_constant R n).
Local Notation B := (@aer_contact_ball_constant R n).
Local Notation M := (@euclidean_lebesgue_measure R n).
Local Notation vol := (@euclidean_unit_ball_volume R n).
Local Notation k := (2*2^+n / B).
Local Notation finite := (@aer_contact_finite_measure R V).

(** Source for [aer_excess_bottom]: blueprint ex:bottom.
    The estimate holds on all sufficiently small strips. The
    bottom scale is chosen before the contact measure h, and
    the set of contacts need not be measurable. *)
Theorem aer_excess_bottom :
    exists L : R, 0 < L /\
    forall (l : R) (mu : measure) (D : set X) (a d e u : R),
    let G := @aer_contact_gaussian R n l in
    let A := @aer_contact_average R n G in
    0 < l -> finite mu -> is_radon_measure mu ->
    mu (~` @aer_contact_cube R n l) = 0%E ->
    borel_set D -> 0 < a -> 0 < d -> 0 < e -> 0 < u ->
    2*d <= B*a*vol ->
    (forall Z, Z `<=` D -> (a%:E * M Z <= mu Z)%E) ->
    exists r : R, 0 < r /\
    forall (s : R) (h : measure) (T : set X),
      0 < s <= r -> finite h ->
      (forall x, T x ->
        [ /\ @aer_contact_room R n l x 1, A mu (x,s) <= d &
          A h (x,s) <= e*A mu (x,s) + 2*A (measure_restrict mu D) (x,s) ]) ->
      fine (h T) <= L*e*fine (mu setT)+u.
Proof.
have [C [cp cover]] := @aer_contact_covering R n.
have pp := @aer_contact_packing_positive R n.
have bp := @aer_contact_ball_constant_pos R n.
have tp := ltr0n R 2.
have kp : 0 < k := divr_gt0 (mulr_gt0 tp (exprn_gt0 n tp)) bp.
exists (C*(k*P)); split; first exact (mulr_gt0 cp (mulr_gt0 kp pp)).
move=> l0 mu D a d e u G A lp fm mr null bd ap dp ep up price pay.
have [v [vp rate]] := @aer_excess_core_rate R n e d C u cp ep dp up.
have [J [jp decay]] := @aer_excess_core_radius R n e ep.
have [H [U [w [hd [br [wp [near [less [extra fv]]]]]]]]] :=
  @aer_excess_core R n mu fm mr D v bd vp.
have [r [rp width]] := @aer_excess_core_width R J w jp wp.
exists r; split=> // s h T size fh test.
have [small js narrow] := width s size.
have sp := (andP size).1.
pose T1 := [set x | T x /\ ball x s `<=` U].
pose T2 := [set x | T x /\ ball x (J*s) `<=` ~` H].
have sub : T `<=` T1 `|` T2.
  move=> x tx; case: (@aer_excess_neighbourhood R n H U w J s x near narrow)=> hx.
  - by left.
  by right.
have upper x (tx : T x) :
    A h (x,s) <= e*A mu (x,s) + 2*A (measure_restrict mu D) (x,s).
  by have [_ _ le] := test x tx.
have low x (tx : T x) : A mu (x,s) <= d by have [_ le _] := test x tx.
have first := @aer_excess_near_exception R n l0 mu h D H U lp fm mr fh fv a d e s C
  ap dp (ltW ep) sp price pay cover bd T1 (fun x hx => upper x hx.1)
  hd (fun x hx => conj hx.2 (low x hx.1)).
have pos x (tx : T x) t (ts : t <= 1) : @aer_contact_room R n l0 x t.
  have [rm _ _] := test x tx.
  move=> y byx; exact (rm y (le_trans byx ts)).
have second := @aer_excess_far_exception R n l0 mu h D H lp fm mr fh e s C J
  (ltW ep) sp cover bd T2 (fun x hx => upper x hx.1)
  (lt_le_trans ltr01 jp) null br
  (fun x hx => conj (pos x hx.1 s small) (conj (pos x hx.1 _ js) hx.2)).
have sum := le_trans (@measure_binary_cover R X h (aer_contact_is_measure fh)
  T T1 T2 sub) (leeD first second).
have fr := @aer_excess_finite_cut R n mu fm mr _ br.
have vk : fine (measure_restrict M (U `\` H) setT) < v.
  by rewrite -lte_fin (@aer_contact_finite_value R V _ fv _) /measure_restrict setIT.
have vr : fine (measure_restrict mu (D `\` H) setT) < v.
  by rewrite -lte_fin (@aer_contact_finite_value R V _ fr _) /measure_restrict setIT.
rewrite -(@aer_contact_finite_value R V h fh T) -EFinD lee_fin in sum.
exact (le_trans sum (rate _ _ _ _ decay vk vr
  (fine_ge0 (measure_nonnegative (aer_contact_is_measure fm) setT)))).
Qed.
End ExcessBottom.
