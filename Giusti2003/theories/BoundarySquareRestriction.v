(** Giusti (2003), Theorem 10.3, p. 353, (10.11).
    A bound for the squared gradient on a boundary patch gives
    the same bound on each smaller measurable piece of the patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import InnerProductUP InnerMetric InnerNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralBounds ExtendedRealOrderTopology
  RestrictedFunctionMeasurability RestrictedTotalLone MeasurableFunctionUP
  MeasurableZeroExtension MeasurableGraphEquivalence PartialFunctionBasic
  SummableRealFunctionUP TotalScalarCutoff VectorDaniellPairingMeasurability
  RadialHolderExtensionPolar.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SquareRestriction.
Variables (R : realType) (X : choiceType) (H : lmodType R).
Variable dot : H -> H -> R.
Hypothesis hDot : is_inner_product dot.
Local Notation N := (inner_norm hDot).
Local Notation T := (inner_metric_space hDot).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variables (A B : set X).
Hypotheses (hBA : B `<=` A) (hB : measure_measurable mu B).
Local Notation nu := (measure_restrict mu A).
Local Notation hNu := (measure_restrict_is_measure hm A).
Local Notation rho := (measure_restrict mu B).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma P := (is_measure_measurable_function gamma (partial_function_total (P : X -> T))).

Theorem giusti_10_3_square_moment_restrict (P : X -> H) a :
  M nu P -> I nu (fun x => (N (P x))^+2) a ->
  M rho P /\ exists b, I rho (fun x => (N (P x))^+2) b /\ b <= a.
Proof.
move=> hP hSquare.
have e : measure_restrict nu B = rho.
  apply: funext=> S.
  have eSet : A `&` (B `&` S) = B `&` S.
    apply/seteqP; split=> x; first by move=> [].
    by move=> h; split=> //; exact: hBA h.1.
  by rewrite /measure_restrict eSet.
split.
  rewrite -e.
  exact: (@measurable_function_for_restricted_measure R X T nu hNu B _ hP).
pose f x := (N (P x))^+2.
pose g := total_scalar_cutoff B f.
have hBM := @measure_restrict_measurable R X mu A B hB.
have hM := @measurable_zero_extension R X (extended_real_line R) nu hNu 0%E B
  (real_total_integrand f) hBM hSquare.1.
have hG : is_measure_measurable_function nu (real_total_integrand g).
  exact: (@measurable_function_graph_equivalent R X _ nu _ _
    (total_scalar_cutoff_integrand_graph B f) hM).
have hDom x : `|g x| <= f x.
  case: (pselect (B x))=> hx.
  - by rewrite /g total_scalar_cutoff_on // ger0_norm // sqr_ge0.
  by rewrite /g total_scalar_cutoff_off // normr0 sqr_ge0.
have [b [hb hBound]] := @real_total_dominated_integral R X nu hNu g f a hG hSquare hDom.
exists b; split; last exact: (le_trans (ler_norm b) hBound).
rewrite -e.
exact: (@restricted_real_integral_cutoff_iff R X nu hNu B f b%:E hBM).2 hb.
Qed.
End SquareRestriction.
