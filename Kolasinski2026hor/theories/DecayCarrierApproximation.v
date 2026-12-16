(** Kolasiński, Lemma 10.7 as used by Theorem 10.8 and
    Corollary 10.14. Express the chosen polynomial model in
    Santilli's approximate differentiability predicate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  MeasureUP MeasureAlmostUP MeasureAlmostBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalIntegralDensity.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import SupportDensityCarrier DecayApproximateDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCarrierApproximation.
Variables (R : realType) (d l : nat).
Local Notation m := d.+1.
Local Notation n := (m+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable U : set X.
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation A := (@mk2_support_density_carrier R n m U V).

Theorem mk2_10_7_density_carrier_santilli_models k (alpha : R) :
  (2 <= m)%N -> (0 < l)%N -> (0 < k)%N -> 0 < alpha < 1 ->
  open U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n m U V U = 0%E ->
  measure_almost_everywhere_on mu A [set z | @santilli_3_8_at_dimension R n m k alpha A z].
Proof.
move=> m2 l0 k0 alpha_range open_U integral_V stationary.
have dim : (m<=n)%N by rewrite leq_addr.
have m0 : (0<m)%N := ltn0Sn d.
have [alpha0 alpha1] := andP alpha_range.
have alpha_bounds : 0<=alpha<=1 by rewrite (ltW alpha0) (ltW alpha1).
have models := @mk2_10_7_decay_yields_approximate_differentiability R d l U V k alpha dim
  m2 l0 k0 alpha_range open_U integral_V stationary.
apply/(@measure_almost_everywhere_on_implication R X mu A _).
apply: (measure_almost_everywhere_mono (local_varifold_weight_is_measure integral_V.1) _ models).
move=> x [_ [T [_ [_ [P candidate]]]]] _.
by split; [exact m0|split; [exact k0|split; [exact alpha_bounds|exists T,dim,P]]].
Qed.

End DecayCarrierApproximation.
