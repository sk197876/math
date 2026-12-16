(** O'Neil (1963), Lemma 1.4. Use a total real representative
    of an integrable inner-convolution function, defined by its
    finite section values almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import ExtendedRealOrderTopology PartialFunctionUP MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureSummableFiniteValues SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma oneil_convolution_real_representative (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (F : partial_function X (extended_real_line R)) (a : R) :
  is_measure mu -> is_measure_integral mu F a%:E ->
  exists f : X -> R, is_measure_integral mu (real_total_integrand f) a%:E /\
    measure_almost_everywhere mu [set x | partial_function_graph F x (f x)%:E].
Proof.
move=> measure_mu int_F.
have selectable x : exists u : R, partial_extended_finite_locus F x -> partial_function_graph F x u%:E.
  case: (pselect (partial_extended_finite_locus F x))=> [[z [graph finite_z]]|absent].
  - by exists (fine z)=> _; rewrite fineK.
  by exists 0=> /absent.
have [f law] := choice selectable.
have finite := @measure_summable_finite_almost R X mu measure_mu F (ex_intro _ a int_F).
have agrees : measure_almost_everywhere mu [set x | partial_function_graph F x (f x)%:E].
  exact: (measure_almost_everywhere_mono measure_mu law finite).
exists f; split; last exact agrees.
apply: (@measure_integral_almost_equal R X mu measure_mu _ _ _ int_F).
apply: (measure_almost_everywhere_mono measure_mu _ agrees)=> x Fx.
exists (f x)%:E; split; first exact Fx.
by rewrite real_total_integrand_graph.
Qed.

Lemma oneil_convolution_nonnegative_real_representative (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (F : partial_function X (extended_real_line R)) (a : R) :
  is_measure mu -> is_measure_integral mu F a%:E ->
  (forall (x : X) (u : R), partial_function_graph F x u%:E -> 0 <= u) ->
  exists f : X -> R, (forall x, 0 <= f x) /\ is_measure_integral mu (real_total_integrand f) a%:E /\
    measure_almost_everywhere mu [set x | partial_function_graph F x (f x)%:E].
Proof.
move=> measure_mu int_F nonnegative.
have [f [f_integral agrees]] := oneil_convolution_real_representative measure_mu int_F.
pose g x := Num.max 0 (f x).
have value x : partial_function_graph F x (f x)%:E -> g x = f x.
  by move=> Fx; rewrite /g (max_idPr (nonnegative x (f x) Fx)).
have same : measure_almost_everywhere mu [set x | partial_function_graph F x (g x)%:E].
  apply: (measure_almost_everywhere_mono measure_mu _ agrees)=> x Fx.
  change (partial_function_graph F x (g x)%:E).
  by rewrite (value x Fx).
exists g; split; first by move=> x; rewrite /g le_max lexx.
split; last exact same.
apply: (@measure_integral_almost_equal R X mu measure_mu _ _ _ f_integral).
apply: (measure_almost_everywhere_mono measure_mu _ agrees)=> x Fx.
exists (f x)%:E; split; first by rewrite real_total_integrand_graph.
by rewrite real_total_integrand_graph (value x Fx).
Qed.
