(** OpenAI (2026), Lemma 5.2.
    The path in the unit chart. *)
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

From OpenAI2026aer Require Import ExcessUnitLedger ExcessLogPath ExcessEstimates
  ExcessLogSource ExcessRegularTime ExcessLargeParameters ExcessParameters
  ExcessLocal NearHitGaussian.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessUnitPath.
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

Variables (s v t b C0 c N0 L0 : R) (w w0 : X -> line).
Local Notation top := (@aer_excess_roof R t b).
Local Notation d0 := (E (-t)).
Local Notation h := (E (-(2*b))).
Local Notation ga := (fun u => term T (term0 u)).
Local Notation H0 := (fun u => h/4*(ga u+d0)).
Local Notation mass := (fun u => M u w).
Local Notation tilt := (fun u => D u w).
Local Notation cost := (fun u => U u w).
Local Notation source := (fun u => S0 (g u w)).
Local Notation grow := (fun (L0 : R -> R) v => E v^+2*L0 (E v)).
Local Notation A := (grow mass).
Local Notation F0 := (fun u => F u).
Local Notation W := (grow F0).
Local Notation rate := (fun u => E u^+2*(source (E u)-H0 (E u))).
Local Notation path := (fun u => L s <= u <= L top).
Local Notation B0 := (1+(C+3)).
Local Notation B := ((B0+1)*(1+@aer_near_hit_factor R n)).
Local Notation L1 := (@aer_excess_regular_constant R 10 B L0).
Local Notation mu := (measure_pushforward J T).
Local Notation periodic := (fun u r => S0 (fun z => G l (u-J z,r))).
Local Notation hit := (@aer_excess_contact R n l mu (E (-(b^+2))) top w0
  periodic h (background l d0 T) x s v).
Hypotheses (cw : continuous w) (values : forall z, 0 <= w z <= 1)
  (off : forall z, ~ patch z -> w z = 0)
  (on : forall z, mdist y0 z <= 1 -> w z = 1).
Variable radial : R -> R -> Prop.

(** Source for [aer_excess_unit_path]: blueprint ex:new-path and
    ex:envelope. The Gaussian cutoff is fixed before
    varying the radius. The datum for the radial term
    can therefore retain its meaning at every scale. *)
Theorem aer_excess_unit_path :
  @aer_excess_log_source R n B0 c N0 -> @aer_excess_log_path R B C0 L0 ->
  1 <= C -> 1 < t -> 20 <= b -> L t <= b/2 -> b^+4 <= t -> 20*L t <= b ->
  16*(n%:R+1) <= b -> N0 <= b -> L0 <= b ->
  0 < h <= 1 -> top <= 1 -> top <= c*h^+2/t^+2 ->
  (T setT <= d0%:E)%E -> mdist z0 x <= 1 -> hit ->
  (forall z, v <= z -> 2*t*z <= top ->
     F z <= C0*(tilt z+cost z)+d0/2) ->
  (forall u, s <= u <= top ->
    exists z err, [ /\ radial u z, 0 <= a*z, `|err| <= u^+2*H0 u &
      diff (fun y => y^+2*mass y) u
        ((u^+2*(2*mass u-tilt u)+u^+2*(a*z)+err)/u) ]) ->
  exists e I z dA Z0,
    (forall u, path u -> radial (E u) (z u)) /\
    @aer_excess_estimates R (L s) (L v) (L top) e t b L0 C0 C
      A I Z0 dA rate (fun u => E u^+2*(a*z u)) (grow H0) F0 tilt cost L1.
Proof.
move=> src supply c1 t1 large lt high gain wide nb low hp short small
  budget near active cells der.
have hn := ltW (andP hp).1.
have sp := active.2.1.
have sv := (andP active.2.2.1).1.
have vr := (andP active.2.2.1).2.
have sr := le_trans sv (ltW vr).
have [_ _ _ act dom] := @aer_contact_chart_action R n 0 1 a N H rho P Q P q
  ltr01 ap mn rn mh rh mp pr mq rq mp pr qp tv (fun _ => lexx _) C 0 c1
  (introT andP (conj (lexx _) ler01)).
have cw0 : continuous (fun z : Z l => w (shifted z)).
  move=> z; exact (@continuous_comp (Z l) X line shifted w z
    (@aer_excess_shift_continuous R n z) (@cw (shifted z))).
have in0 z (hz : mdist x (J z) < 1) : w (shifted z) = 1.
  by apply: on; rewrite aer_contact_shift_distance; exact (ltW hz).
destruct (src t h s v top (b^+2) x T S0 (fun z => w (shifted z)) w0 (ltW t1)
    hp short small mt rt budget act dom near cw0 (fun z => values _) in0 active) as
  [cont contact upper cap [Z0 [g0 [zero first bank integ rates]]]].
have [z [dA [win bal]]] := @aer_excess_unit_ledger R n a N H rho P Q q C
  ap mn rn mh rh mp pr mq rq x qp tv mt rt s top t h w hn cw values off Z0 radial
  sp sr c1 zero first bank der.
have parts := @aer_excess_unit_bounds R n a N H rho P Q q
  ap mn rn mh rh mp pr mq rq x qp tv mt rt t h w hn cw values off.
have aw u : A u <= W u by have [le _ _] := parts u.
have dw u : grow tilt u <= W u by have [_ le _] := parts u.
have paid u : grow H0 u <= h/4*(W u+E (2*u-t)) by have [_ _ le] := parts u.
have [e [I data]] := supply n s v t b N0 C F0 tilt cost A Z0 dA rate g0
  (fun u => E u^+2*(a*z u)) (grow H0) sp sv (ltW vr) t1 large lt high gain
  wide nb low cont contact (fun u _ => aw u) upper cap bal (rates _ _)
  (fun u _ => paid u) (fun u _ => dw u) cells.
by exists e,I,z,dA,Z0.
Qed.
End ExcessUnitPath.
