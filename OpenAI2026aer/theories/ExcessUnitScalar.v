(** OpenAI (2026), Lemma 5.2.
    The weighted scalar estimate on the unit chart. *)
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
  NearHitMeasure ContactProbability ContactBad ExcessUnitTests
  ExcessCellAverage ExcessCellCost ExcessCellMass ExcessUnitPeriod.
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


Section ExcessUnitScalar.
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
  (mr : is_measure rho) (rr : is_radon_measure rho)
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

Local Notation B := (@aer_contact_ball_constant R n).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation overlap := ((4*((20:R)+1))^+n).
Local Notation scalar C0 := (C0*E 1*(overlap*E 1)).
Local Notation en H0 := ((P H0+Q H0)%E).
Hypotheses (mt : is_measure T) (rt : is_radon_measure T).

(** Source for [aer_excess_periodic_bound]: blueprint
    eq:ex:maximiser-bounds. The constant in the cutoff
    comparison is independent of every chart parameter. *)
Definition aer_excess_periodic_bound (c : R) :=
    forall (l T d s : R) (x : X) (Y0 : metricType R)
      (j0 : Y0 -> X) (tau : set Y0 -> \bar R) (w : Y0 -> line),
    let B := radon_value tau in
    let mu := measure_pushforward j0 tau in
    let K := fun y => @aer_gaussian R V x s n (j0 y) in
    16 <= l -> 1 <= T -> 0 < d -> 0 < s -> s <= c/T^+2 ->
    compact (@setT Y0) -> continuous j0 -> (forall y, S l (j0 y)) ->
    is_measure tau -> is_radon_measure tau -> (tau setT <= d%:E)%E ->
    @aer_contact_room R n l x 1 -> continuous w ->
    (forall y, 0 <= w y <= 1) -> (forall y, mdist x (j0 y) < 1 -> w y = 1) ->
    @aer_contact_average R n (G l) mu (x,s) <= B (fun y => w y * K y)+d/4.

(** Source for [aer_excess_periodic_bound_exists]: blueprint
    eq:ex:maximiser-bounds. *)
Lemma aer_excess_periodic_bound_exists :
    exists c : R, 0 < c /\ aer_excess_periodic_bound c.
Proof. exact (@aer_excess_unit_period R n). Qed.

(** Source for [aer_excess_unit_scalar]: blueprint
    eq:ex:maximiser-bounds and eq:ex:derivatives.
    The two losses come from replacing the periodised
    charge and discarding the Gaussian tail. *)
Theorem aer_excess_unit_scalar (c : R) :
    aer_excess_periodic_bound c ->
    forall (T0 b s C0 d0 : R) (f : X -> line),
    let h := s/(40*T0) in
    let U0 := E (-(b^+2/2))*h^+n in
    let delta := E (-(b^+2)) in
    0 < s -> 1 <= T0 -> 0 < d0 -> 0 <= C0 ->
    s <= c/T0^+2 -> 2*T0*s <= 1 ->
    (T setT <= d0%:E)%E -> mdist z0 x <= 1 ->
    continuous f -> (forall z, 0 <= f z <= 1) ->
    (forall z, mdist y0 z <= 1 -> f z = 1) ->
    (forall z, ~ patch z -> f z = 0) ->
    B^-1 * (80*T0^+2)^+n * delta <= E (-(b^+2/2)) ->
    F (2*T0*s) <= delta -> F (2*s) <= 1 ->
    (5*2^+n)*E (-(T0^+2/8)) <= d0/4 ->
    (forall p, mdist (0 : X) p <= 2*1 ->
      (a%:E * tau (ball p (20*h)%R) <= U0%:E)%E ->
      (a%:E * tau (ball p h) <=
        C0%:E * (a%:E * en (ball p (20*h)%R)))%E) ->
    F s <= scalar C0*(D s f+U s f)+d0/2.
Proof.
have gap0 : (1:R)+1 <= 4*1 by lra.
move=> period T0 b s C0 d0 f h U0 delta sp t1 dp cn small room
  budget near cf values on off paid high large tail estimate.
have lp : 0 < l by rewrite /l mulr1 ltr0n.
have cz := @compact_metric_subset_whole R V (S l) (@aer_contact_cube_compact R n l).
have cj := @metric_subset_inclusion_continuous R V (S l).
have fm := @aer_contact_node_finite R n (Z l) J T cz cj mt rt.
have mid := @aer_contact_midpoint_room R n l 1 (ltac:(by rewrite /l !mulr1 ltr_nat)).
have centre0 : @aer_contact_room R n l x 1.
  apply: (@aer_contact_room_subset R n l z0 x _ _ mid).
  apply: (le_trans (lerD near (lexx _))); exact gap0.
pose w := fun z : Z l => f (shifted z).
have cw : continuous w.
  move=> z; exact (@continuous_comp (Z l) X line shifted f z
    (@aer_excess_shift_continuous R n z) (cf _)).
have full z (le : mdist x (J z) < 1) : w z = 1.
  by apply: on; rewrite aer_contact_shift_distance ltW.
have base := period l T0 d0 s x (Z l) J T w (ltac:(by rewrite /l mulr1))
  t1 dp sp small cz cj (fun z => set_valP z) mt rt budget centre0 cw
  (fun z => values _) full.
have [hp fit _ ts _] := @aer_excess_cell_radius R T0 s sp t1.
have guard : T0*s+s <= 1.
  apply: (le_trans (lerD (lexx _) ts)); apply: (le_trans _ room).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
have mass := @aer_excess_cell_mass R n l _ x lp fm s T0 b sp t1 paid high.
have le := @aer_excess_cell_average R n 0 1 a ltr01 ap rho P Q
  mr rr mp pr mq rq x s T0 h C0 U0 f sp t1 hp fit guard near cf values on
  cn mass estimate.
rewrite (@aer_excess_shifted R n a ap x P s f mp pr cf off)
  (@aer_excess_shifted R n a ap x Q s f mq rq cf off) in le.
have tp := mulr_gt0 (ltr0n R 2) sp.
have limit := le_trans (andP (@aer_near_hit_majorant R n (Z l) J T cz cj mt rt
  l x lp (2*s) tp)).2 large.
have cost := ler_piMr (mulr_ge0 (mulr_ge0 (ler0n R 5) (exprn_ge0 n (ler0n R 2)))
  (ltW (real_exponential_positive laws (-(T0^+2/8))))) limit.
apply: (le_trans base).
apply: (le_trans (lerD le (lexx _))).
rewrite -addrA lerD2l.
by apply: (le_trans (lerD (le_trans cost tail) (lexx _))); lra.
Qed.
End ExcessUnitScalar.
