(** Federer (1969), 4.2.29, p. 435. The exact variation
    multiplies by the absolute coefficient of an oriented
    block, while the normalized vector retains its sign. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  ExteriorGrading CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion CurrentRepresentableLinear CurrentRadonSupport
  CurrentSupportExtensionality CurrentScaledIntegrationRepresentation
  OpenCurrentDensityUP CurrentRepresentedDensityVariation
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP CurrentPositiveUnitRepresentation
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureDensityUP
  MeasureDensity MeasureDensityTransfer TopologicalBorel RadonBorelRegularity
  BorelRegularMeasureUP
  MeasureScaleIntegral MeasureSubsetConstantIntegral MeasureIntegralUP
  MeasureSubsetIntegral MeasureIntegralGraphEquivalence MeasureIntegralBounds
  MeasureIntegralUniqueness SummableRealFunctionUP PartialFunctionBasic
  PartialFunctionExtensionality ExtendedRealOrderTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentScaledVariationAndOrientation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation C := (@current_space R h2 n W hW p).
Local Notation WT := (current_domain R n W).
Local Notation Rep := (@is_integration_representable_current R h2 n p W hW).
Local Notation VN := (@current_vector_mass R h2 n p).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n p).
Local Notation mu T hT := (@NormalisedCurrent.measure R h2 n p W hW T hT).
Local Notation eta T hT := (@NormalisedCurrent.auxiliary_density R h2 n p W
  hW T hT).
Local Notation normal T hT := (@NormalisedCurrent.laws R h2 n p W hW T hT).
Local Notation base T hT := (normalised_distribution_representation_laws
  (normal T hT)).
Variable T : C.
Hypothesis hT : Rep T.
Variable c : R.
Variable hC : Rep (c *: T).
Local Notation gamma := (mu T hT).
Local Notation delta := (mu (c *: T) hC).
Local Notation xi := (eta T hT).
Local Notation zeta := (eta (c *: T) hC).
(** Source for [original_variation_measure_laws]: the original normalized
  measure of the unscaled current, supporting
    Federer 4.2.29, pp. 434–435. *)
Let original_variation_measure_laws := distribution_representation_measure
  (base T hT).
(** Source for [original_variation_radon_laws]: the Radon property of the
  original variation, supporting
    Federer 4.2.29, pp. 434–435. *)
Let original_variation_radon_laws := distribution_representation_radon (base
  T hT).
(** Source for [original_normalization_laws]: the original positive
  unit-density representation, supporting
    Federer 4.2.29, pp. 434–435. *)
Let original_normalization_laws := distribution_representation_measure (base
  (c *: T) hC).
(** Source for [scaled_normalization_laws]: the normalization laws for the
  scaled current, supporting
    Federer 4.2.29, pp. 434–435. *)
Let scaled_normalization_laws := distribution_representation_radon (base (c
  *: T) hC).

(** Source for [current_scaled_variation]: the absolute
    multiplier in the variation identity of Federer 4.2.29,
    p. 435, for every subset of the original current domain. *)
Theorem current_scaled_variation : delta = measure_scale `|c| gamma.
Proof.
case: (eqVneq c 0)=> hc; last first.
- have hRep := @current_nonzero_scaled_integration_representation R h2 n p
    W hW gamma xi T c hc (base T hT).
  have hField : @is_locally_integrable_open_current_density R h2 n p W gamma
      (fun x : WT => c *: xi x) := conj
  (distribution_representation_weak_measurable hRep)
      (distribution_representation_compact_norm hRep).
  have hVar := @current_represented_original_variation R h2 n p W hW gamma
  original_variation_measure_laws original_variation_radon_laws
    (fun x : WT => c *: xi x) hField (c *: T) hRep hC.
  pose f := real_total_integrand (fun x : WT => VN (c *: xi x)).
  pose g := real_total_integrand (fun _ : WT => `|c|).
  have hD : is_measure_density gamma f delta.
    rewrite hVar; exact: measure_with_density_laws.
  have hAE : measure_almost_equal gamma f g.
    apply: (@measure_almost_everywhere_mono R WT gamma
  original_variation_measure_laws _ _ _
      (normalised_distribution_density_unit_norm (normal T hT))).
    move=> x hx; exists (`|c|%:E); split; rewrite real_total_integrand_graph //.
    by rewrite (real_seminorm_scale hVN.1) hx mulr1.
  have hD' := @measure_density_almost_equal R WT gamma delta
  original_variation_measure_laws f g hD hAE.
  have hReg := radon_borel_regular original_variation_measure_laws
  original_variation_radon_laws.
  have hRDel := radon_borel_regular original_normalization_laws
  scaled_normalization_laws.
  have hEqual A : @borel_set WT A -> delta A = (`|c|%:E * gamma A)%E.
    move=> hA.
    have hMeas := borel_regular_borel_measurable
  original_variation_measure_laws hReg hA.
    have hNonnegative : (0 <= `|c|%:E)%E by rewrite lee_fin normr_ge0.
    have hI := @measure_nonnegative_constant_subset_integral R WT gamma A
      (`|c|%:E) original_variation_measure_laws hMeas hNonnegative.
    have eG : g = partial_function_total (fun _ : WT => (`|c|%:E :
  extended_real_line R)).
      apply: partial_function_graph_extensionality=> x y.
      by rewrite /g real_total_integrand_graph.
    rewrite (hD' A) /measure_subset_upper_integral eG.
    exact: (measure_upper_integral_unique
  (measure_upper_integral_specification gamma _)
      hI.2.1).
  apply: funext=> A; rewrite /measure_scale; apply/eqP; rewrite eq_le.
  apply/andP; split.
  + have [E [hAE' [hBE eE]]] := borel_regular_cover hReg A.
    by apply: le_trans (@measure_mono R WT delta original_normalization_laws
  A E hAE') _;
      rewrite hEqual // eE.
  have [E [hAE' [hBE eE]]] := borel_regular_cover hRDel A.
  rewrite eE (hEqual E hBE).
  apply: lee_wpmul2l; first by rewrite lee_fin normr_ge0.
  exact: (@measure_mono R WT gamma original_variation_measure_laws A E hAE').
have eT : c *: T = 0 by rewrite hc scale0r.
have hSupp : @current_support R h2 n W hW p (c *: T) = set0.
  apply/seteqP; split; last by move=> x [].
  exact: (@current_empty_support_iff_zero R h2 n p W hW (c *: T)).2 eT.
have hZero := @current_radon_outside_support_null R h2 n p W hW (c*:T) hC.
have e : [set x : WT | ~ @current_support R h2 n W hW p (c*:T) (set_val x)] =
  setT.
  rewrite hSupp; apply/seteqP; by split=> x _.
rewrite e in hZero.
have eScale : `|c|%:E = 0%E by rewrite hc normr0.
apply: funext=> A; rewrite /measure_scale eScale mul0e.
exact: (@measure_null_subset R WT delta original_normalization_laws A setT
  (@subsetT WT A) hZero).
Qed.

(** Source for [current_scaled_positive_orientation]: the
    normalized density on each positive multiple in Federer
    4.2.29, p. 435 agrees with the original normalized vector. *)
Lemma current_scaled_positive_orientation : 0 < c ->
  measure_almost_everywhere delta [set x | zeta x = xi x].
Proof.
move=> hc.
have hRep := @current_nonzero_scaled_integration_representation R h2 n p
  W hW gamma xi T c (lt0r_neq0 hc) (base T hT).
exact: (@current_positive_unit_density_agreement R h2 n p W hW gamma xi c hc
  (c*:T) hRep (normalised_distribution_density_unit_norm (normal T hT)) hC).
Qed.

(** Source for [current_scaled_negative_orientation]: a
    negative block coefficient in Federer 4.2.29, p. 435
    reverses the actual normalized orientation. *)
Lemma current_scaled_negative_orientation : c < 0 ->
  measure_almost_everywhere delta [set x | zeta x = - xi x].
Proof.
move=> hc.
have hPos : 0 < -c by rewrite oppr_gt0.
have hNonzero : c != 0 by rewrite -oppr_eq0; exact: lt0r_neq0 hPos.
have hRep := @current_nonzero_scaled_integration_representation R h2 n p
  W hW gamma xi T c hNonzero (base T hT).
have hRep' : @is_current_integration_representation R h2 n p W hW
    (c *: T) gamma (fun x : WT => (-c) *: (- xi x)).
  have e : (fun x : WT => (-c) *: (-xi x)) = (fun x : WT => c *: xi x).
    by apply: funext=> x; rewrite scalerN scaleNr opprK.
  by rewrite e.
have hUnit : measure_almost_everywhere gamma [set x : WT | VN (-xi x) = 1].
  apply: (@measure_almost_everywhere_mono R WT gamma
  original_variation_measure_laws _ _ _
    (normalised_distribution_density_unit_norm (normal T hT))).
  move=> x hx; change (VN (-xi x) = 1).
  by rewrite (real_seminorm_negate hVN.1).
exact: (@current_positive_unit_density_agreement R h2 n p W hW gamma
  (fun x => -xi x) (-c) hPos (c*:T) hRep' hUnit hC).
Qed.
End CurrentScaledVariationAndOrientation.
