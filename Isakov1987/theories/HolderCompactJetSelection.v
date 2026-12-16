(** Isakov (1987), proof of Theorem 2, pp. 284–285. On a
    compact set of arbitrarily large measure, select the actual
    Taylor jets with bounded Hölder remainder as in Theorem 1. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner EuclideanMetricSeparability RealPower MeasureUP MeasureBasic MetricDensities
  MeasureRestriction MeasureAlmostUP PartialFunctionUP PartialContinuityUP PartialFunctionBasic PartialFunctionPreimages
  MeasurableFunctionUP SymmetricMultiIndices.
From Isakov1987 Require Import ApproximateJet PolynomialSampling JetIndexBounds CompactJetSelection CompactApproximateJet
  HolderApproximateJet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolderCompactJetSelection.
Variables (R : realType) (n m r : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation LM := (@euclidean_lebesgue_is_measure R n).
Local Notation M := (symmetric_multi_index n).
Local Notation degree := (@symmetric_multi_degree n).
Local Notation zero := (symmetric_multi_zero n).
Variables (A : set X) (f : M -> X -> Y) (alpha : R).
Local Notation g := (@isakov_1_extended_coefficients R n m r A f).
Local Notation T := (@isakov_1_taylor_polynomial R n m r).
Local Notation distance x y := (N n (y-x)).
Local Notation bad h x b := ((A `\` [set x]) `&` [set y : X |
  b*((distance x y)^+r*real_power (distance x y) alpha) < N m (h zero y-T h zero x y)]).

Theorem isakov_2_compact_holder_jet_selection (epsilon : R) :
  measure_measurable L A -> (L A < +oo)%E ->
  @isakov_1987_approximate_holder_remainder_jet R n m r A f alpha -> 0 < epsilon ->
  exists K : set X,
    [ /\ compact K, K `<=` A, (L (A `\` K) < epsilon%:E)%E,
      (forall a, partial_function_continuous_on K (partial_function_total (g a))) &
      forall x, K x -> exists b : R, 0 < b /\
        partial_function_graph (metric_density n (measure_restrict L (bad g x b))) x 0%E ].
Proof.
move=> measured_A finite_A [measurable_f approx_f] epsilon0.
pose P := @isakov_lemma_1_degree_indices n r.
pose I := 'I_(#|P|).
pose index (i : I) := @isakov_1_multi_index n r (enum_val i).
pose good := [set x : X | exists b : R, 0 < b /\
  partial_function_graph (metric_density n (measure_restrict L (bad f x b))) x 0%E].
have [D [countable_D dense_D]] := @euclidean_metric_separable R m.
have measurable_g a : is_measure_measurable_function L (partial_function_total (g a)) :=
  @isakov_1_extended_coefficient_measurable R n m r A f a measured_A finite_A (measurable_f a).
have [K [compact_K [included [error continuous_K]]]] := @isakov_1_compact_good_jet R X Y I L A good D
  (fun i => partial_function_total (g (index i))) epsilon LM (@euclidean_lebesgue_radon R n)
  countable_D dense_D measured_A finite_A approx_f (fun i => measurable_g (index i)) epsilon0.
have K_A : K `<=` A by move=> x Kx; exact: (included x Kx).1.
exists K; split=> //.
- move=> a; case small: (degree a <= r)%N.
  + pose b := @isakov_1_bound_index n r a small.
    have pb : b \in P.
      change (is_true ((@isakov_lemma_1_degree_indices n r) b)).
      by rewrite isakov_1_degree_indicesE isakov_1_bound_indexK.
    pose i : I := enum_rank_in pb b.
    have value_i : index i = a by rewrite /index /i (enum_rankK_in pb) ?isakov_1_bound_indexK.
    by rewrite -value_i; exact: continuous_K.
  + have const : g a = fun _ => (0:Y) by apply: funext=> x; rewrite /g small.
    rewrite const; constructor.
    * by rewrite partial_function_total_domain.
    * move=> U open_U; rewrite partial_function_total_preimage.
      case: (pselect (U 0))=> U0.
      -- exists setT; split; first exact: openT.
         by apply/seteqP; split=> x [Kx _]; split.
      -- exists set0; split; first exact: open0.
         apply/seteqP; split=> x [_ inside]; last exact: False_rect _ inside.
         exact: False_rect _ (U0 inside).
- move=> x Kx.
  have [b [b0 good_x]] := (included x Kx).2.
  exists b; split; first exact b0.
  have zero_degree : (degree zero <= r)%N by rewrite symmetric_multi_degree_zero leq0n.
  have value_y y Ay := @isakov_1_extended_coefficients_agree R n m r A f zero y zero_degree Ay.
  have taylor_y y := @isakov_1_taylor_agrees_on_domain R n m r A f zero x y (K_A x Kx).
  have -> : bad g x b = bad f x b.
    apply/seteqP; split=> y; move=> [[Ay different] above_error]; split=> //.
    + by move: above_error; rewrite /mkset /= (value_y y Ay) taylor_y.
    + by rewrite /mkset /= (value_y y Ay) taylor_y.
  exact: good_x.
Qed.

End HolderCompactJetSelection.
