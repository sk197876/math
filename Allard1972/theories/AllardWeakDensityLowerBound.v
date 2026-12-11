(** Allard (1972), 5.4, p. 450, with a joint subsequence
    hypothesis. Along a weakly convergent sequence with
    variation uniformly bounded on W and mass below the
    density threshold tending to zero there, the limit
    has lower density at least d almost everywhere in W.
    Any common subsequence with these properties suffices.

    The printed separate lower limits allow disjoint
    subsequences; the proof requires one subsequence to
    satisfy both bounds. As in 5.4, points without density
    are negligible by 5.1(4). The relatively compact open
    sets used in 2.7(2) exhaust W. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality functions reals constructive_ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricDensities MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure
  MeasureAlmostUP MeasureAlmostBasic TopologicalBorel PartialFunctionUP
  PartialFunctionBasic PartialFunctionPreimages MeasurableFunctionUP
  ExtendedRealOrderTopology CountableOrderIntervals.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalVarifoldOpenRestriction AllardLocalWeightRegularity AllardCompactnessStatement
  AllardLocalFirstVariation AllardWeakTopology AllardBesicovitchMeasures
  AllardDensityExistence AllardExtendedLimits AllardWeakDensityCompactDomain.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakDensityLowerBound.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (U W : set X) (d : R).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation weight V := (@local_varifold_weight R n k U V).
Local Notation variation V := (@allard_local_total_first_variation R n k U V).
Variables (V_ : nat -> set L -> \bar R) (V : set L -> \bar R).
Local Notation mu := (weight V).
Local Notation mu_ := (fun i => weight (V_ i)).
Local Notation eta_ := (fun i => variation (V_ i)).
Local Notation density i := (metric_density k (mu_ i)).
Local Notation low i := (partial_function_preimage (density i) [set t | (t < d%:E)%E]).
Local Notation high i := (partial_function_preimage (density i) (~` [set t | (t < d%:E)%E])).
Local Notation result := [set x : X | (d%:E <= lower_metric_density k mu x)%E].

Theorem allard_5_4_joint_sequence (M : R) :
  open U -> open W -> W `<=` U -> 0 < d ->
  (forall i, allard_local_varifold (V_ i)) -> allard_local_varifold V ->
  (forall i C, compact C -> C `<=` U -> (eta_ i C < +oo)%E) ->
  (V_ : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L) ->
  (forall i, (eta_ i W <= M%:E)%E) ->
  limn_esup (fun i => mu_ i (W `&` low i)) = 0%E ->
  measure_almost_everywhere_on mu W result.
Proof.
move=> open_U open_W W_U d0 is_V_ is_V finite_V_ weak bounded bad_mass.
have measure_mu := allard_local_weight_is_measure is_V.
have measure_V i := allard_local_weight_is_measure (is_V_ i).
have [K [O [compact_K open_O _ O_cover]]] := open_set_compact_exhaustion open_W.
have all_strata i := @allard_5_1_4 R n k U (V_ i) open_U (is_V_ i) (finite_V_ i).
have measurable_high i : measure_measurable (mu_ i) (high i).
  rewrite partial_function_preimage_complement.
  apply: (@measure_measurable_difference R X (mu_ i) (measure_V i)).
  - rewrite -partial_function_preimage_whole.
    exact: (@measurable_function_open_preimage R X (extended_real_line R) (mu_ i)
      (density i) (all_strata i).2 _ openT).
  - apply: (@measurable_function_open_preimage R X (extended_real_line R) (mu_ i)
      (density i) (all_strata i).2).
    exact: order_strict_lower_ray_open.
have local_almost j : measure_almost_everywhere_on mu (O j) result.
  pose G i := O j `&` high i.
  have K_U := subset_trans (compact_K j).2 W_U.
  have O_W := subset_trans (open_O j).2 (compact_K j).2.
  have O_int : O j `<=` interior (K j).
    move=> x Ox; apply: filterS (open_nbhs_nbhs (conj (open_O j).1 Ox)).
    exact: (open_O j).2.
  apply: (@allard_5_4_of_density_strata_compact_domain R n k U (O j) (K j) d V_ V G
    open_U (open_O j).1 (compact_K j).1 K_U O_int d0 is_V_ is_V finite_V_ weak).
  - move=> i; split; first exact: subIsetl.
    apply: (@measure_measurable_intersection R X (mu_ i) (measure_V i) _ _ _ (measurable_high i)).
    exact: allard_local_weight_borel_measurable (is_V_ i) (open_borel_set (open_O j).1).
  - apply: le_lt_trans _ (ltac:(by rewrite ltey) : (M%:E < +oo)%E).
    apply: limn_einf_le_frequently=> i; exists i=> //.
    exact: le_trans (measure_mono (allard_local_total_first_variation_is_measure (is_V_ i)) O_W) (bounded i).
  - suff at_most : (limn_esup (fun i => mu_ i (O j `\` G i)) <= 0)%E.
      apply/le_anti/andP; split=> //.
      apply: le_trans _ (limn_einf_sup _).
      apply: limn_einf_ge=> b small; apply: nearW=> i.
      exact: le_trans (ltW small) (measure_nonnegative (measure_V i) _).
    apply: limn_esup_le=> b positive.
    have eventually_small : \forall i \near \oo, (mu_ i (W `&` low i) < b%:E)%E.
      apply: limn_esup_lt; by rewrite bad_mass.
    apply: (filterS _ eventually_small)=> i small.
    apply: le_trans _ (ltW small).
    have missing_null : mu_ i (~` partial_function_domain (density i)) = 0%E :=
      measurable_function_domain (all_strata i).2.
    have cover : O j `\` G i `<=` (W `&` low i) `|` (~` partial_function_domain (density i)).
      move=> x [Ox outside]; case: (pselect (partial_function_domain (density i) x)); last by right.
      move=> [t graph]; left; split; first exact: O_W x Ox.
      have td : (t < d%:E)%E.
        rewrite ltNge; apply/negP=> td; apply: outside; split=> //.
        exists t; split=> //.
        by change (~ is_true (t < d%:E)%E); rewrite ltNge td.
      by exists t.
    have h := measure_binary_cover (measure_V i) cover.
    by rewrite missing_null adde0 in h.
  - move=> i x [_ [t [graph above]]].
    have [_ same] := (@metric_density_graph R X k (mu_ i) x t).1 graph.
    rewrite same leNgt; apply/negP; exact: above.
apply: (measure_null_subset measure_mu _
  (@measure_null_countable_union R X nat mu measure_mu setT (fun j => O j `\` result)
    (countableP _) (fun j _ => local_almost j)))=> x [Wx fail].
have [j _ Ox] := O_cover x Wx.
by exists j; [|split].
Qed.

End WeakDensityLowerBound.
