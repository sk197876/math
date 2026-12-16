(** OpenAI (2026), Lemma 5.2.
    The integral and its two derivatives. *)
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
  ContactAction LocalisationSigned NearHitCutoff NearHitSource NearHitRetention
  NearHitGaussian NearHitMeasure NearHitKernel ExcessLogIntegral ExcessRetain
  ExcessGrowthRate ExcessRateLaw ExcessLocal.
From Federer Require Import RealCurveDerivativeUP LebesgueScalarMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessSourceBank.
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
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation avg l0 := (@aer_contact_average R n (G l0)).
Local Notation int a b f v := (is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
  (real_total_integrand f) v%:E).

(** Source for [aer_excess_source_bank]: blueprint ex:new-path and
    eq:ex:derivatives. The first radius is the lower
    limit of integration. Bounds on the derivatives
    use the charge with its periodised kernel. *)
Theorem aer_excess_source_bank (C : R) : 0 <= C ->
    exists c : R, 0 < c /\
    forall (l T eta s v rho delta : R) (x : X) (Y0 : metricType R)
      (j0 : Y0 -> X) (tau : set Y0 -> \bar R)
      (A : (Y0 -> R) -> R) (w : Y0 -> line) (w0 : X -> line),
    let d := E (-T) in
    let B := radon_value tau in
    let m := B (fun _ => 1) in
    let mu := measure_pushforward j0 tau in
    let nu := @aer_localisation_background R n l d Y0 j0 tau in
    let P := fun u t => A (fun y => G l (u-j0 y,t)) in
    let K := fun t y => @aer_gaussian R V x t n (j0 y) in
    let S0 := fun t => A (fun y => w y * K t y) in
    let H := fun t => eta/4*(B (K t)+d) in
    let f := fun t => E t^+2*(S0 (E t)-H (E t)) in
    let W := fun t => E t^+2*avg l mu (x,E t) in
    16 <= l -> 1 <= T -> 0 < eta <= 1 ->
    rho <= c*eta^+2/T^+2 ->
    compact (@setT Y0) -> continuous j0 -> (forall y, S l (j0 y)) ->
    is_measure tau -> is_radon_measure tau ->
    @aer_contact_action R Y0 setT A (C* m) -> m <= d ->
    (forall p : Y0 -> line, continuous p ->
      `|A p| <= C * B (fun y => `|p y|)) ->
    @aer_contact_room R n l x 1 -> continuous w ->
    (forall y, 0 <= w y <= 1) -> (forall y, mdist x (j0 y) < 1 -> w y = 1) ->
    @aer_excess_contact R n l mu delta rho w0 P eta nu x s v ->
    exists Z0 g : R -> R,
      [ /\ Z0 (L s) = 0, 0 <= f (L s),
        forall t, L s <= t <= L rho -> D Z0 t (f t) /\ 0 <= Z0 t,
        forall t, L s <= t <= L rho ->
          int s (E t) (fun u => u*(S0 u-H u)) (Z0 t) &
        forall a b, @aer_excess_rate_law R a b T
          ((C+1)*(1+@aer_near_hit_factor R n)) W f g ].
Proof.
move=> cn.
have [c [cp keep]] := @aer_excess_retain R n C cn.
exists c; split=> // l T eta s v rho delta x Y0 j0 tau A w w0
  d B m mu nu P K S0 H f W width t1 ep small cy cj inside mt rt
  act mass dom room cw wr full [_ [sp [sv [_ [_ [_ [start pay]]]]]]].
have dp : 0 < d := real_exponential_positive laws _.
have lp : 0 < l by apply: (lt_le_trans _ width); rewrite ltr0n.
have sr := le_trans (andP sv).1 (ltW (andP sv).2).
destruct (keep l T eta d s rho x Y0 j0 tau A w width t1 ep dp sp sr small
  cy cj inside mt rt act mass dom room cw wr full start pay)
  as [Z0 [pos [sign [zero bank]]]].
have en := introT andP (conj (ltW (andP ep).1) (andP ep).2).
pose F := fun t => avg l mu (x,t).
have major := @aer_near_hit_majorant R n Y0 j0 tau cy cj mt rt l x lp.
destruct (@aer_excess_rate R n V Y0 x j0 tau cy cj mt rt A (C* m) C w
  act cn dom cw wr eta d en T F erefl major) as [g rates].
exists Z0,g; split=> //.
- by move=> t it; have [der pn _] := bank t it.
by move=> t it; have [_ _ int0] := bank t it.
Qed.
End ExcessSourceBank.
