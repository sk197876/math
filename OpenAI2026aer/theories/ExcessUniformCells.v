(** OpenAI (2026), Lemma 5.2.
    Uniformity of the weighted scalar estimate during a run. *)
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

From OpenAI2026aer Require Import ExcessUnitScalar ExcessLargeParameters
  ExcessParameters ExcessErrorRate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessUniformCells.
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

Variables (t b v C0 c : R) (f : X -> line).
Local Notation top := (@aer_excess_roof R t b).
Local Notation d0 := (E (-t)).
Local Notation delta := (E (-(b^+2))).
Local Notation eta := (E (-(2*b))).
Hypotheses (t1 : 1 < t) (fp : 8 <= b) (logT : L t <= b/2)
  (small : b^+4 <= t) (vp : 0 < v) (cn : 0 <= C0)
  (cp : 0 < c) (period : @aer_excess_periodic_bound R n c)
  (cc : c^-1 <= b) (base : L (B^-1) <= b) (eighty : L 80 <= b)
  (dim : 8*(n%:R+1) <= b) (size : 4*1*(5*2^+n) <= b)
  (budget : (T setT <= d0%:E)%E) (near : mdist z0 x <= 1)
  (cf : continuous f) (values : forall z, 0 <= f z <= 1)
  (on : forall z, mdist y0 z <= 1 -> f z = 1)
  (off : forall z, ~ patch z -> f z = 0)
  (hit : forall r, v <= r <= 2*top -> F r <= delta).

(** Source for [aer_excess_uniform_cells]: blueprint
    eq:ex:maximiser-bounds and eq:ex:derivatives. The charge
    threshold applies at both dilations used to estimate
    the discarded terms. *)
Theorem aer_excess_uniform_cells :
    (forall s, 0 < s -> 1 <= t -> 2*t*s <= 1 ->
      let h := s/(40*t) in
      forall p, mdist (0 : X) p <= 2*1 ->
      (a%:E * tau (ball p (20*h)%R) <= (E (-(b^+2/2))*h^+n)%:E)%E ->
      (a%:E * tau (ball p h) <=
        C0%:E * (a%:E * en (ball p (20*h)%R)))%E) ->
    forall s, v <= s -> 2*t*s <= top ->
      F s <= scalar C0*(D s f+U s f)+d0/2.
Proof.
move=> supply s vs room.
have sp := lt_le_trans vp vs.
have tp := lt_trans ltr01 t1.
have f4 := le_trans (ltac:(by rewrite ler_nat) : (4:R) <= 8) fp.
have lt : L t <= b by move: fp logT; lra.
have first : s <= 2*s by apply: ler_peMl (ltW sp) _; rewrite ler1n.
have next : 2*s <= 2*t*s by rewrite -mulrA; exact
  (ler_wpM2l (ler0n R 2) (ler_peMl (ltW sp) (ltW t1))).
have last : top <= 2*top.
  by apply: ler_peMl (ltW (real_exponential_positive laws _)) _; rewrite ler1n.
have large : F (2*t*s) <= delta :=
  hit (introT andP (conj (le_trans vs (le_trans first next)) (le_trans room last))).
have high : F (2*s) <= delta :=
  hit (introT andP (conj (le_trans vs first) (le_trans next (le_trans room last)))).
have short : delta <= 1.
  by rewrite -[leRHS](real_exponential_zero laws) real_exponential_order
    oppr_le0 sqr_ge0.
have paid := @aer_excess_cell_cost R n t b B tp lt
  (@aer_contact_ball_constant_pos R n) base eighty dim.
have paid0 := @aer_excess_edge_rate R t b tp fp small n 1 size.
rewrite mul1r in paid0.
have cheap : (5*2^+n)*E (-(t^+2/8)) <= d0/4.
  have e1 : eta <= 1.
    rewrite -[leRHS](real_exponential_zero laws) real_exponential_order oppr_le0.
    exact (mulr_ge0 (ler0n R 2) (le_trans (ler0n R 8) fp)).
  have le := ler_piMl (ltW (real_exponential_positive laws (-t))) e1.
  apply: (le_trans paid0); rewrite mulrAC.
  exact (ler_wpM2r (ltac:(by rewrite invr_ge0 ler0n) : (0:R) <= 4^-1) le).
have roof := @aer_excess_patch_room R t b t1 f4 logT.
have top1 : top <= 1.
  have le : 1 <= 2*t := le_trans (ltW t1) (ler_peMl (ltW tp) (ltac:(by rewrite ler1n) : (1:R) <= 2)).
  exact (le_trans (ler_peMl (ltW (real_exponential_positive laws _)) le) roof).
have fit := le_trans room top1.
have narrow := (@aer_excess_strip_room R t b t1 f4 logT c cp cc).2.
have bound := le_trans (le_trans first next) (le_trans room narrow).
exact (@aer_excess_unit_scalar R n a rho P Q ap mr rr mp pr mq rq x mt rt c period
  t b s C0 d0 f sp (ltW t1) (real_exponential_positive laws _) cn bound fit
  budget near cf values on off paid large (le_trans high short) cheap
  (supply s sp (ltW t1) fit)).
Qed.
End ExcessUniformCells.
