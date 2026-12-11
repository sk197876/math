(** Giusti (2003), Theorem 2.14, p. 67.
    A strong finite moment bound gives the weak endpoint needed in
    the two Marcinkiewicz interpolation steps. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP MeasureSubsetIntegral
  RealSubsetIntegralGraph SummableRealFunctionUP RealPower.
From Giusti2003 Require Import JohnNirenbergCellMarkov.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StrongEndpoint.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable g : X -> R.

Theorem giusti_2_14_power_chebyshev (s t b : R) :
  0 < s -> 0 < t ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (g x) s)) b%:E ->
  (mu [set x | (t < g x)%R] <= (b / real_power t s)%:E)%E.
Proof.
move=> hs ht hI.
pose F x := real_power (g x) s.
have hPos : 0 < real_power t s := real_power_strictly_positive s ht.
have hJ : is_measure_subset_integral mu setT (real_total_integrand F) b%:E.
  apply: ((@real_subset_integral_total R X mu setT F F b%:E
    (fun _ _ => erefl) (fun x h => False_ind _ (h I))).2).
  exact: hI.
have h := @giusti_2_3_cell_chebyshev R X mu hMu setT F b (real_power t s) hPos
  (fun x _ => real_power_nonnegative (g x) s) hJ.
apply: le_trans _ h; apply: (@measure_mono R X mu hMu)=> x hx.
split; first by [].
exact: (@real_power_strict_monotone R t (g x) s (ltW ht) hx hs).
Qed.

Corollary giusti_2_14_strong_to_weak (s t b l A : R) :
  0 < s -> 0 < t ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (g x) s)) l%:E ->
  l <= real_power A s * b ->
  (mu [set x | (t < g x)%R] <= (real_power A s / real_power t s)%:E * b%:E)%E.
Proof.
move=> hs ht hI hBound.
apply: le_trans (@giusti_2_14_power_chebyshev s t l hs ht hI) _.
rewrite -EFinM lee_fin mulrAC.
have hInv : 0 <= (real_power t s)^-1.
  by rewrite invr_ge0; exact: real_power_nonnegative.
exact: (@ler_wpM2r R _ hInv _ _ hBound).
Qed.
End StrongEndpoint.
