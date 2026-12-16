(** OpenAI (2026), Section 8, blueprint in:new-variables,
    eq:in:weightcomparison. Weighted second moments. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric HilbertFormCompactness InnerProductUP InnerProductLaws Bilinear
  FiniteCoordinates InnerCauchy.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardOrthogonalProjectors.
From OpenAI2026aer Require Import RadialProjection IntegralCauchy
  RadialKernel RadialWeights TiltBlock.
From OpenAI2026aer Require Import WeightIdentity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightComparison.
Variable R : realType.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation ae := (measure_almost_everywhere mu).

(** Source for [aer_real_integral_bound_ae]: blueprint in:frequency,
    integration of an absolute error bound on the support. *)
Lemma aer_real_integral_bound_ae (f g : X -> R) (a b : R) :
  int f a -> int g b -> ae [set x | `|f x| <= g x] -> `|a| <= b.
Proof.
move=> fi gi pt.
have upper : a <= b.
  apply: (aer_real_integral_le_ae mm fi gi).
  apply: (measure_almost_everywhere_mono mm _ pt)=> x le.
  exact: (le_trans (ler_norm _) le).
have lower : -1*a <= b.
  apply: (aer_real_integral_le_ae mm (real_total_integral_scale mm (-1) fi) gi).
  apply: (measure_almost_everywhere_mono mm _ pt)=> x le.
  rewrite /= mulN1r; apply: (le_trans (ler_norm _) _).
  by rewrite normrN.
by rewrite mulN1r in lower; rewrite ler_norml; apply/andP; split=> //;
  rewrite lerNl.
Qed.

Variables (p : nat) (r d : R) (a t z e b h : X -> R).
Local Notation f x := (a x * aer_phi p r (t x)).
Local Notation g x := (a x * aer_psi p r (t x)).
Local Notation ee x := (r^+2 * (f x * e x)).
Local Notation rr x := (g x * t x * b x).
Local Notation hh x := (g x * z x * h x).

(** Source for [aer_weight_comparison]: blueprint in:new-variables,
    eq:in:weightcomparison, first and second inequalities. Here z
    is the squared displacement and t the squared base distance. *)
Theorem aer_weight_comparison (H E R0 F G : R) :
  (2 <= p)%N -> 0 < r ->
  ae [set x | 0 <= t x /\ 0 <= z x /\ 0 <= a x /\ 0 <= h x <= 1 /\
    1-h x <= e x /\ 1-h x <= 4*b x /\
    (t x < r^+2 -> z x <= d^+2*r^+2)] ->
  int (fun x => hh x) H -> int (fun x => ee x) E -> int (fun x => rr x) R0 ->
  int (fun x => f x * z x) F -> int (fun x => g x * z x) G ->
  F <= H + d^+2*E /\ G <= H + d^+2*(2 * p%:R*E + 4*R0).
Proof.
move=> p2 r0 pt hi ei ri fi gi.
split.
- apply: (aer_real_integral_le_ae mm fi (real_total_integral_add mm hi
    (real_total_integral_scale mm (d^+2) ei))).
  apply: (measure_almost_everywhere_mono mm _ pt)=> x [tx [zx [ax [hx [he [hb ht]]]]]].
  exact: (aer_pointwise_weights p2 r0 tx zx ax hx he hb ht).1.
apply: (aer_real_integral_le_ae mm gi (real_total_integral_add mm hi
  (real_total_integral_scale mm (d^+2) (real_total_integral_add mm
    (real_total_integral_scale mm (2 * p%:R) ei) (real_total_integral_scale mm 4 ri))))).
apply: (measure_almost_everywhere_mono mm _ pt)=> x [tx [zx [ax [hx [he [hb ht]]]]]].
exact: (aer_pointwise_weights p2 r0 tx zx ax hx he hb ht).2.
Qed.
End WeightComparison.
