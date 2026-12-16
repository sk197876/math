(** OpenAI (2026), Lemma 5.2.
    The two balances on the unit chart. *)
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
  ContactThreshold MassVariation ContactChart ContactCombination
  ContactMassOrder ContactPlacement ContactPlacementTests ContactChartComponents
  GaussianProbes GaussianCutoff ContactDomination ExcessTranslation
  NearHitMeasure ContactProbability ExcessUnitTests
  ExcessLedger ExcessBank.
From Federer Require Import RealCurveDerivativeUP.
From Federer Require Import MonotoneDaniellIntegralUP.
From Federer Require Import RealNormUP Hom FunctionLatticeUP.
From Federer Require Import NormMetricScaleContinuity.
From Federer Require Import EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureScaleIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessUnitLedger.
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
Local Notation measure := (set X -> \bar R).
Local Notation d := (@aer_contact_displacement R n 0 1).
Local Notation y z := (J z-d).
Local Notation ball := (@metric_closed_ball R V).
Local Notation patch := (ball 0 (4*1)%R).
Local Notation pos := (@positive_function_lattice R X
  (@compactly_supported_continuous_functions R X)).
Local Notation value := (@radon_value R V).
Local Notation term := (@radon_value R (Z l)).
Variable a : R.
Local Notation place := (@aer_contact_placed_measure R n 0 1 a).
Variables N H rho P Q : measure.
Variables q C : R.
Local Notation tau := (@aer_contact_total R V rho P Q).
Local Notation T := (place tau).
Local Notation S0 := (@aer_contact_combination R (Z l)
  (place N) (place H) (place P) (place Q) (place P) q C 0).
Hypothesis ap : 0 < a.
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q).
Variable x : X.
Local Notation y0 := (x-d).
Local Notation gauss s := (@aer_gaussian R V x s n).
Local Notation f0 s f := (aer_local_gaussian y0 s f).
Local Notation g s f := (fun z : Z l => f (y z)*gauss s (J z)).

Local Notation F s := (@aer_contact_average R n (G l) (measure_pushforward J T) (x,s)).
Local Notation M s f := (a*(value N (f0 s f)-q*value H (f0 s f))).
Local Notation D s f := (a*value P (f0 s f)).
Local Notation U s f := (a*value Q (f0 s f)).
Local Notation shifted := (fun z : Z l => J z-d).
Local Notation term0 s := (fun z : Z l => gauss s (J z)).

Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Hypotheses (qp : 0 <= q)
  (tv : aer_total_variation (aer_mass_action mn rn mh rh q) rho)
  (mt : is_measure T) (rt : is_radon_measure T).
Variables (s r t h : R) (w : X -> line).
Local Notation d0 := (E (-t)).
Local Notation ga := (fun v => term T (term0 v)).
Local Notation H0 := (fun v => h/4*(ga v+d0)).
Local Notation mass := (fun v => M v w).
Local Notation tilt := (fun v => D v w).
Local Notation cost := (fun v => U v w).
Local Notation source := (fun v => S0 (g v w)).
Local Notation grow := (fun (L0 : R -> R) v => E v^+2*L0 (E v)).
Local Notation A := (grow mass).
Local Notation W := (grow (fun v => F v)).
Local Notation rate := (fun v => E v^+2*(source (E v)-H0 (E v))).
Local Notation path := (fun v => L s <= v <= L r).
Hypotheses (hn : 0 <= h) (cw : continuous w)
  (values : forall z, 0 <= w z <= 1) (off : forall z, ~ patch z -> w z = 0).

Local Lemma excess_components (v d y z : R) :
    0 <= d -> 0 <= y -> `|v|+d+y <= z -> v <= z /\ d <= z.
Proof.
move=> dn yn le; have := ler_norm v; have := normr_ge0 v; split; lra.
Qed.

Local Lemma excess_unit_terms v : 0 < v ->
    [ /\ 0 <= tilt v, 0 <= cost v, 0 <= ga v <= F v,
      M v w <= F v & D v w <= F v ].
Proof.
move=> vp.
destruct (@aer_excess_unit_tests R n a N H rho P Q q ap mn rn mh rh mp pr mq rq
    x qp tv mt rt v w vp cw values off) as [dn yn body local0 cost0].
have [gn high] := andP cost0.
have le := le_trans body (le_trans local0 high).
have [le1 le2] := excess_components dn yn le.
by split.
Qed.

(** Source for [aer_excess_unit_bounds]: blueprint
    eq:ex:derivatives. The charge includes the variation
    of the mass error and the full tilt. *)
Theorem aer_excess_unit_bounds v :
    [ /\ A v <= W v, grow tilt v <= W v &
      grow H0 v <= h/4*(W v+E (2*v-t)) ].
Proof.
have vp := real_exponential_positive laws v.
have [_ _ /andP[_ high] aw dw] := excess_unit_terms vp.
split; first exact (ler_wpM2l (sqr_ge0 _) aw).
- exact (ler_wpM2l (sqr_ge0 _) dw).
have eqn : E (2*v-t) = E v^+2*d0.
  by rewrite expr2 -!(real_exponential_add laws); congr (E _); ring.
rewrite eqn -mulrDr mulrCA.
apply: (ler_wpM2l (divr_ge0 hn (ler0n R 4))).
by apply: (ler_wpM2l (sqr_ge0 _)); rewrite lerD2r.
Qed.

(** Source for [aer_excess_unit_ledger]: blueprint eq:ex:bank.
    The physical radial integral is retained at
    every radius down to the contact scale. *)
Theorem aer_excess_unit_ledger (Z0 : R -> R) (radial : R -> R -> Prop) :
    0 < s -> s <= r -> 1 <= C ->
    Z0 (L s) = 0 -> 0 <= rate (L s) ->
    (forall v, path v -> diff Z0 v (rate v) /\ 0 <= Z0 v) ->
    (forall v, s <= v <= r ->
      exists z err, [ /\ radial v z, 0 <= a*z, `|err| <= v^+2*H0 v &
        diff (fun u => u^+2* mass u) v
          ((v^+2*(2* mass v-tilt v)+v^+2*(a*z)+err)/v) ]) ->
    exists z dA : R -> R,
      (forall v, path v -> radial (E v) (z v)) /\
      @aer_excess_balance R (L s) (L r) C A Z0 dA rate (grow tilt) (grow cost)
        (fun v => E v^+2*(a*z v)) (grow H0).
Proof.
move=> sp sr cp zero first bank der.
apply: (@aer_excess_ledger R s r a C mass tilt cost source H0 Z0 radial
  sp sr cp zero first bank _ der).
move=> v /andP[sv _].
have [dn yn /andP[gn _] _ _] := excess_unit_terms (lt_le_trans sp sv).
split=> //.
- exact (mulr_ge0 (divr_ge0 hn (ler0n R 4))
    (addr_ge0 gn (ltW (real_exponential_positive laws _)))).
exact (@aer_excess_signed_test R n a N H P Q q C ap mn rn mh rh
  mp pr mq rq x v w cw off).
Qed.
End ExcessUnitLedger.
