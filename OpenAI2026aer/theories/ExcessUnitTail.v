(** OpenAI (2026), Section 5.3. The two Gaussian tails. *)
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
From OpenAI2026aer Require Import GaussianDivergence.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  MeasureRestriction TopologicalBorel RealTotalCharacteristicBounds.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardImageVarifoldMaps.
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
  NearHitMeasure ContactProbability ExcessIntegration ExcessTailWeight
  ExcessChartTail ExcessUnitTests.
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


Section ExcessUnitTail.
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
Variable mu : measure.
Local Notation T := (place mu).
Hypotheses (ap : 0 < a) (mm : is_measure mu) (rm : is_radon_measure mu).
Variable x : X.
Local Notation y0 := (x-d).
Local Notation gauss s := (@aer_gaussian R V x s n).
Local Notation shifted := (fun z : Z l => J z-d).
Local Notation term0 s := (fun z : Z l => gauss s (J z)).

Variables (L0 s : R) (K : set X) (f eta : X -> R)
  (df : R_n R n -> Hom (R_n R n) R^o).
Local Notation W := (aer_gaussian_weight y0 s).
Local Notation tail := ((5*2^+n)*E (-(L0^+2/8))).
Local Notation high := (@aer_excess_outer_weight R n y0 L0 s f).
Local Notation g t := (term T (term0 t)).
Local Notation price w := (a*value mu w).

(** Source for [aer_excess_unit_tail]: blueprint eq:ex:moment-derivative.
    The same two tests occur in the integration of the mass
    and in the integration of the total charge. Only the
    first inequality retains the Gaussian at radius s. *)
Theorem aer_excess_unit_tail (D0 : R) :
    0 <= L0 -> 0 < s -> L0*s <= 1 ->
    compact K -> aer_chart_cutoff y0 K 1 f eta df ->
    (forall z, ~ patch z -> f z = 0 /\ eta z = 0) ->
    (forall z, eta z <= D0) -> 0 <= D0 ->
    [ /\ price (W f) <= (1+L0^+2)*g s+tail*g (2*s),
      price (W eta) <= D0*tail*g (2*s) &
      price high <= tail*g (2*s) ].
Proof.
move=> tn sp room ck cut off cap dn.
have [mt [rt _]] := @aer_contact_placed_laws R n 0 1 a ltr01 ap mu mm rm.
have cz := @compact_metric_subset_whole R V (S l) (@aer_contact_cube_compact R n l).
have shift := @aer_excess_shift_continuous R n.
have kernel v : (fun z : Z l => @aer_gaussian R V y0 v n (shifted z)) =
    term0 v.
  by apply: funext=> z; exact (@aer_excess_representatives R n x v z).
have eval0 := @aer_contact_placed_weight_test R n 0 1 a ltr01 ap mu mm rm.
have cf := aer_chart_cutoff_continuous cut.
have fo z (nz : ~ K z) := (aer_cutoff_outside cut nz).1.
have eo z (nz : ~ K z) := (aer_cutoff_outside cut nz).2.
have kw := aer_gaussian_weight_test y0 ck cf fo sp.
have ke := aer_gaussian_weight_test y0 ck (aer_cutoff_envelope cut) eo sp.
have cg0 := aer_local_gaussian_test y0 (2*s) ck cf fo.
have ch : continuous (high : X -> line).
  move=> z; exact (@continuousM R X (fun _ => tail) _ z
    (@cst_continuous X line tail z) (cg0.1 z)).
have wo z (nz : ~ patch z) : W f z = 0.
  by rewrite /aer_gaussian_weight /aer_local_gaussian (off z nz).1 !mul0r.
have we z (nz : ~ patch z) : W eta z = 0.
  by rewrite /aer_gaussian_weight /aer_local_gaussian (off z nz).2 !mul0r.
have ho z (nz : ~ patch z) : high z = 0.
  by rewrite /high /aer_excess_outer_weight /aer_local_gaussian (off z nz).1
    mul0r mulr0.
have comp (w : X -> line) (cw : continuous w) :
    continuous (fun z : Z l => w (shifted z)).
  exact (@continuous_function_composition (Z l) X line shifted w shift cw).
have cg := comp _ (@aer_gaussian_kernel_continuous R n y0 s).
have cg2 := comp _ (@aer_gaussian_kernel_continuous R n y0 (2*s)).
rewrite -(eval0 _ kw.1 wo) -(eval0 _ ke.1 we) -(eval0 _ ch ho)
  -(kernel s) -(kernel (2*s)).
split.
- apply: (@aer_excess_pair R (Z l) T cz mt rt _ _ _ (1+L0^+2) tail
    (comp _ kw.1) cg cg2)=> z.
  apply: (le_trans (@aer_excess_bulk R n y0 L0 s 1 K f eta df tn sp cut (shifted z))).
  rewrite lerD2r; apply: (ler_wpM2l (addr_ge0 ler01 (sqr_ge0 L0))).
  exact (ler_piMl (ltW (aer_gaussian_positive y0 n sp _))
    (andP (aer_cutoff_values cut _)).2).
- apply: (@aer_excess_linear R (Z l) T cz mt rt _ _ (D0*tail)
    (comp _ ke.1) cg2)=> z.
  rewrite -mulrA.
  exact (@aer_excess_edge R n y0 L0 s 1 K f eta df tn sp room cut D0
    (shifted z) dn (cap _)).
apply: (@aer_excess_linear R (Z l) T cz mt rt _ _ tail
  (comp _ ch) cg2)=> z.
have cost := mulr_ge0 (mulr_ge0 (ler0n R 5) (exprn_ge0 n (ler0n R 2)))
  (ltW (real_exponential_positive (@RealExponential.laws R) (-(L0^+2/8)))).
apply: (ler_wpM2l cost).
exact (ler_piMl (ltW (aer_gaussian_positive y0 n (mulr_gt0 (ltr0n R 2) sp) _))
  (andP (aer_cutoff_values cut _)).2).
Qed.
End ExcessUnitTail.
