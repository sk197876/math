(** Federer (1969), 4.1.28, p. 386,
    implication (3) to (4): the
    pointwise sum of density lengths
    is finite almost everywhere because
    the sum of their L1 norms
    is finite. Reuse 2.4.8, p. 84,
    and the original finite upper-integral
    consequence of 2.4.2, p. 81. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasureUpperIntegralPositivePart
  SummableRealFunctionUP
  TotalNonnegativeSeriesIntegral NonnegativeSum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [finite_integral_nonnegative_series_almost]:
    the absolutely summable pointwise lengths
    used in the sum eta of
    4.1.28, p. 386. Both the
    ambient measure and individual functions
    may be unbounded. The original
    scalar integral laws supply the
    almost-everywhere conclusion. *)
Theorem finite_integral_nonnegative_series_almost (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (f : nat -> X -> R) (a : nat -> R) :
  is_measure mu -> (forall i x, (0 <= f i x)%R) ->
  (forall i, is_measure_integral mu (real_total_integrand (f i)) (a i)%:E) ->
  nonnegative_sum setT (fun i => (a i)%:E) < +oo ->
  measure_almost_everywhere mu [set x |
    nonnegative_sum setT (fun i => (f i x)%:E) < +oo].
Proof.
move=> hMu hNonnegative hIntegral hFinite.
have hPositive i x : 0 <= (f i x)%:E by rewrite lee_fin; exact: hNonnegative.
have hEach i : is_measure_integral mu
    (partial_function_total (fun x => ((f i x)%:E : extended_real_line R))) (a i)%:E.
  apply: (@measure_integral_graph_equivalent R X mu _ _ (a i)%:E _ (hIntegral i))
    => x y; exact: real_total_integrand_graph.
have hSeries := @total_nonnegative_series_integral R X mu hMu
  (fun i x => (f i x)%:E) (fun i => (a i)%:E) hPositive hEach.
have hUpper := @measure_upper_integral_unique R X mu
  (partial_function_total (fun x => nonnegative_sum setT (fun i => (f i x)%:E)))
  _ _ (measure_upper_integral_specification mu _) hSeries.2.1.
have hUpperFinite : measure_upper_integral mu
    (partial_function_total (fun x => nonnegative_sum setT (fun i => (f i x)%:E))) < +oo.
  by rewrite hUpper.
have hAlmost := (@measure_finite_upper_integral_consequences R X mu hMu
  (partial_function_total (fun x => nonnegative_sum setT (fun i => (f i x)%:E)))
  hUpperFinite).2.
apply: (@measure_almost_everywhere_mono R X mu hMu _ _ _ hAlmost)
  => x [y [hValue hFiniteAt]].
change (nonnegative_sum setT (fun i => (f i x)%:E) = y) in hValue.
subst y.
exact: hFiniteAt.
Qed.
