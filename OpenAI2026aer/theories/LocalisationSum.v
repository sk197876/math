(** OpenAI (2026), Lemma 4.2. Summation of the estimate
    for the separate translates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd.
From OpenAI2026aer Require Import GaussianKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section LocalisationSum.
Variable R : realType.

(** Source for [aer_localisation_sum]: blueprint ct:localization.
    Sum the two terms in a pointwise estimate when the unweighted
    sums on the right have known finite values. *)
Lemma aer_localisation_sum (I : choiceType) (f g : I -> R) (F G a b c : R) :
  (forall z, 0 <= f z) -> (forall z, 0 <= g z) ->
  nonnegative_sum setT (fun z => (f z)%:E) = F%:E ->
  nonnegative_sum setT (fun z => (g z)%:E) = G%:E ->
  0 <= a -> 0 <= b -> 0 <= c ->
  (forall z, a*f z <= b*f z + c*g z) ->
  a*F <= b*F + c*G.
Proof.
move=> pf pg sf sg ap bp cp le.
have fp z (_ : @setT I z) : (0 <= (f z)%:E)%E by rewrite lee_fin.
have gp z (_ : @setT I z) : (0 <= (g z)%:E)%E by rewrite lee_fin.
have first z (i : @setT I z) : (0 <= b%:E * (f z)%:E)%E.
  by rewrite -EFinM lee_fin mulr_ge0.
have last z (i : @setT I z) : (0 <= c%:E * (g z)%:E)%E.
  by rewrite -EFinM lee_fin mulr_ge0.
rewrite -lee_fin EFinD !EFinM -sf -sg
  -(nonnegative_sum_scale ap fp) -(nonnegative_sum_scale bp fp)
  -(nonnegative_sum_scale cp gp) -(nonnegative_sum_add first last).
apply: nonnegative_sum_mono=> z _.
by rewrite -!EFinM -EFinD lee_fin.
Qed.
End LocalisationSum.
