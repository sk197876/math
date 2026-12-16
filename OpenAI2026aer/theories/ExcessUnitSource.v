(** OpenAI (2026), Lemma 5.2.
    The source and charge at a contact centre. *)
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
  ExcessGrowthRate ExcessRateLaw ExcessLocal ExcessSourceBank
  ExcessChargeScale ContactThreshold.
From Federer Require Import RealCurveDerivativeUP LebesgueScalarMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessUnitSource.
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

Let l := (16*1 : R).
Local Notation Y0 := (Z l).
Local Notation J := (j l).
Local Notation z0 := (centre l).

(** Source for [aer_excess_unit_source]: blueprint ex:new-path and
    eq:ex:derivatives. Retain the lower endpoint of
    the integral and all charge bounds from the hit. *)
Theorem aer_excess_unit_source (C : R) : 0 <= C ->
    exists c N : R, 0 < c /\ 0 < N /\
    forall (T eta s v rho a0 : R) (x : X)
      (tau : set Y0 -> \bar R) (A : (Y0 -> R) -> R)
      (w : Y0 -> line) (w0 : X -> line),
    let d := E (-T) in
    let B := radon_value tau in
    let m := B (fun _ => 1) in
    let mu := measure_pushforward J tau in
    let nu := background l d tau in
    let P := fun u t => A (fun y => G l (u-J y,t)) in
    let K := fun t y => @aer_gaussian R V x t n (J y) in
    let S0 := fun t => A (fun y => w y * K t y) in
    let H := fun t => eta/4*(B (K t)+d) in
    let f := fun t => E t^+2*(S0 (E t)-H (E t)) in
    let W := fun t => E t^+2*avg l mu (x,E t) in
    let path := fun t => L v <= t <= L rho in
    1 <= T -> 0 < eta <= 1 -> rho <= 1 ->
    rho <= c*eta^+2/T^+2 ->
    is_measure tau -> is_radon_measure tau -> (tau setT <= d%:E)%E ->
    @aer_contact_action R Y0 setT A (C* m) ->
    (forall p : Y0 -> line, continuous p ->
      `|A p| <= C * B (fun y => `|p y|)) ->
    mdist z0 x <= 1 -> continuous w ->
    (forall y, 0 <= w y <= 1) -> (forall y, mdist x (J y) < 1 -> w y = 1) ->
    @aer_excess_contact R n l mu (E (-a0)) rho w0 P eta nu x s v ->
    [ /\ continuous (W : line -> line),
      W (L v) = E (2*L v-a0),
      forall t, path t -> W t <= E (2*t-a0),
      forall t, path t -> W t <= E (2*t-T-n%:R*t+N) &
      exists Z0 g : R -> R,
        [ /\ Z0 (L s) = 0, 0 <= f (L s),
          forall t, L s <= t <= L rho -> D Z0 t (f t) /\ 0 <= Z0 t,
          forall t, L s <= t <= L rho ->
            int s (E t) (fun u => u*(S0 u-H u)) (Z0 t) &
          forall a b, @aer_excess_rate_law R a b T
            ((C+1)*(1+@aer_near_hit_factor R n)) W f g ] ].
Proof.
have gap0 : (1:R)+1 <= 4*1 by lra.
move=> cn.
have [c [cp make]] := @aer_excess_source_bank R n C cn.
have [N [np control]] := @aer_excess_charge_scale R n.
exists c,N; split=> //; split=> // T eta s v rho a0 x tau A w w0 d B m mu
  nu P K S0 H f W path t1 ep r1 small mt rt budget act dom near cw wr full hit.
have cz := @compact_metric_subset_whole R V (S l) (@aer_contact_cube_compact R n l).
have cj := @metric_subset_inclusion_continuous R V (S l).
have fm := @aer_contact_node_finite R n Y0 J tau cz cj mt rt.
have mass : fine (mu setT) <= d.
  rewrite -lee_fin (@aer_contact_finite_value R V mu fm setT)
    /mu /measure_pushforward preimage_setT; exact budget.
have mm : m <= d.
  have one := @constant_integral R Y0 tau mt (radon_compact_finite rt cz) 1.
  rewrite mul1r in one.
  by rewrite /m /B (radon_valueP one); rewrite /mu /measure_pushforward
    preimage_setT in mass.
have width : 16 <= l by rewrite /l mulr1.
have mid := @aer_contact_midpoint_room R n l 1 (ltac:(by rewrite /l !mulr1 ltr_nat)).
have room : @aer_contact_room R n l x 1.
  apply: (@aer_contact_room_subset R n l z0 x _ _ mid).
  apply: (le_trans (lerD near (lexx _))); exact gap0.
have sp := hit.2.1.
have sv := (andP hit.2.2.1).1.
have vr := ltW (andP hit.2.2.1).2.
have vp := lt_le_trans sp sv.
have rl : rho <= l by apply: (le_trans r1); rewrite /l mulr1 ler1n.
have bound u (it : v <= u <= rho) :=
  hit.2.2.2.2.2.1 u (introT andP (conj (le_trans sv (andP it).1) (andP it).2)).
destruct (control l v rho T a0 mu x vp vr rl fm mass hit.2.2.2.2.1 bound)
  as [cont value upper cap].
split=> //.
exact (make l T eta s v rho (E (-a0)) x Y0 J tau A w w0 width t1 ep small
  cz cj (fun z => set_valP z) mt rt act mm dom room cw wr full hit).
Qed.
End ExcessUnitSource.
