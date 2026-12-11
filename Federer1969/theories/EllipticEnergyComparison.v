(** Federer (1969), 5.2.3, pp. 534–535: localization of the
    coefficient form and the energy comparison with frozen
    coefficients. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  EuclideanInnerProduct EuclideanHomInnerCharts InnerNorm InnerMetric
  HilbertFormCompactness NormMetric RealNormUP SymmetricForms
  SymmetricOperatorNorm EuclideanLebesgueDimensions EllipticSystemForms
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostBasic
  MeasureAlmostUP PartialExtendedOrderLoci MeasureSubsetIntegral
  MeasureIntegralUP MeasureIntegralComparison RestrictedIntegralIdentity
  SummableRealFunctionUP SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_form_value_sub]: subtraction of
    coefficients in the freezing argument of Federer 5.2.3,
    p. 535, acts by subtraction on the scalar evaluation. *)
Lemma elliptic_form_value_sub (R : realType) (V : lmodType R)
    (A C : S_m V R^o 2) (v w : V) :
  elliptic_form_value (A - C) v w =
    elliptic_form_value A v w - elliptic_form_value C v w.
Proof.
rewrite /elliptic_form_value -[(-C)%R]scaleN1r sform_addE sform_scaleE.
by rewrite scaleN1r.
Qed.

Section EnergyComparison.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space hX).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation M := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Local Notation V := [set x : T | U x].
Local Notation mu := (measure_restrict M V).
Hypothesis hU : measure_measurable M V.

(** Source for [elliptic_energy_upper_perturbation]: the first
    of the final inequalities on p. 535 in Federer 5.2.3.
    The error in a diagonal integral is controlled by d times
    the squared L² norm on the same open set. *)
Theorem elliptic_energy_upper_perturbation
    (A C : X -> S_m H R^o 2) (eta : X -> H) (d a c s : R) :
  (forall x, U x ->
    (symmetric_operator_norm hN.1 (fun q : R^o => (`|q|)%R)
      (C x - A x)%R <= d%:E)%E) ->
  is_elliptic_energy U A eta eta a ->
  is_elliptic_energy U C eta eta c ->
  is_elliptic_gradient_square U eta s ->
  c <= a + d * s.
Proof.
move=> hBound hA hC hGrad.
have hM := euclidean_lebesgue_is_measure R m.
have hm := measure_restrict_is_measure hM V.
have I f q :=
  @restricted_integral_zero_extension_iff R T M hM V
    (real_total_integrand f) q%:E hU.
have hIA := (I _ _).2 hA.
have hIC := (I _ _).2 hC.
have hIG := (I _ _).2 hGrad.
have hSum := real_total_integral_add hm hIA (real_total_integral_scale hm d hIG).
have hAE : measure_almost_everywhere mu V.
  change (M (V `&` ~` V) = 0%E).
  by rewrite setICr (measure_empty hM).
have hc := @measure_integral_monotone R T mu hm _ _ _ _ hIC hSum.
have hLe : (c%:E <= (a + d * s)%R%:E)%E.
  apply: hc.
  apply: (measure_almost_everywhere_mono hm _ hAE)=> x hx.
  exists (elliptic_form_value (C x) (eta x) (eta x))%:E,
    (elliptic_form_value (A x) (eta x) (eta x) + d * (N (eta x)) ^+ 2)%R%:E.
  split; first by apply/real_total_integrand_graph.
  split; first by apply/real_total_integrand_graph.
  rewrite lee_fin.
  have hDiff := @elliptic_form_value_bound R H N hN (C x - A x) d
    (hBound x hx) (eta x) (eta x).
  rewrite elliptic_form_value_sub -mulrA -expr2 in hDiff.
  have hPlain := le_trans (ler_norm
    (elliptic_form_value (C x) (eta x) (eta x) -
     elliptic_form_value (A x) (eta x) (eta x))) hDiff.
  by rewrite [(elliptic_form_value (A x) (eta x) (eta x) + _)%R]addrC
    -lerBlDr.
by move: hLe; rewrite lee_fin.
Qed.
End EnergyComparison.
