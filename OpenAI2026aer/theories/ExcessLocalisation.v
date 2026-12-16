(** OpenAI (2026), Lemma 5.1.
    Localisation with a variable upper endpoint. *)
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
From OpenAI2026aer Require Import ContactNodeMass ContactUniform.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessLocalisation.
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

(** Source for [aer_excess_localise]: blueprint ex:bottom.
    Use a periodic extension in Lemma 4.2 and recover the
    weight at every point of the closed cube. The source
    is the signed functional on that cube. *)
Theorem aer_excess_localise (K : R) : 0 <= K ->
    exists c : R, 0 < c /\
    forall T eta d : R, 1 <= T -> 0 < eta <= 1 -> 0 < d ->
    forall (A : (Z l -> R) -> R) (tau variation : set (Z l) -> \bar R)
      (w : X -> line),
    is_daniell_integral (@compactly_supported_continuous_functions R (Z l)) A ->
    is_measure tau -> is_radon_measure tau -> aer_total_variation A variation ->
    (forall U, (variation U <= K%:E * tau U)%E) ->
    (tau setT <= d%:E)%E ->
    (forall x, 0 <= w x <= 1) ->
    (forall x y, `|w y-w x| <= mdist x y) ->
    (forall x, 1 < mdist z0 x -> w x = 0) ->
    let nu := background l d tau in
    let m := A (fun z => w (J z)) - eta*fine (nu setT) in
    let U := fun (x : X) (s : R) => A (fun z => G l (x-J z,s)) in
    0 < m -> forall (a b : R) (W : set Y),
      @aer_contact_domain R V a b W ->
      @aer_contact_periodic_domain R n l W ->
      @aer_localisation_result R n W (S l) m l (c*eta^+2/T^+2) eta w U nu.
Proof.
move=> kp.
have lp : 0 < l by rewrite /l mulr1 ltr0n.
have [c [cp job]] := @aer_localisation_conclusion R n K 2 16 kp (ltr0n R 16).
exists c; split=> // T eta d t1 /andP[ep e1] dp A tau variation w
  da mt rt tv dom budget values lip off nu m U mp a b W dw per.
have size : 8*(1:R) < l by rewrite /l; lra.
have room := @aer_contact_midpoint_room R n l 1 size.
have le x y : `|w y-w x| <= mdist x y / 1 by rewrite divr1 lip.
have [v [cv [same [vals [period slope]]]]] :=
  @aer_contact_weight_extension R n l 1 z0 w ltr01 size room values le off.
have test : (fun z => v (J z)) = (fun z => w (J z)).
  by apply: funext=> z; exact (same _ (set_valP z)).
have mass : 0 < A (fun z => v (J z)) - eta*fine (nu setT) by rewrite test.
have compactS := @aer_contact_cube_compact R n l.
have bd : (tau setT <= (d*1^+n * E (2*T))%:E)%E.
  apply: (le_trans budget); rewrite lee_fin expr1n mulr1.
  apply: (ler_peMr (ltW dp)).
  by rewrite -[leLHS](real_exponential_zero (@RealExponential.laws R))
    real_exponential_order; lra.
have width : 16*1 <= l := lexx _.
have res := job (S l) A tau variation compactS da mt rt tv dom
  1 l T eta d ltr01 width t1 ep e1 dp bd v cv vals period slope
  (@aer_contact_cover_cube R n l lp) mass a b W dw per.
rewrite test [c*eta^+2*1]mulr1 in res.
have [sigma [pr [inside [mh [rh [total [support signs]]]]]]] := res.
exists sigma; split=> //; split=> //; split=> //; split=> //.
split=> //; split=> // x s hit near.
have [vx hi low] := signs x s hit near.
rewrite (same x (inside _ hit).2.1) in vx.
by split.
Qed.
End ExcessLocalisation.
