(** Allard (1972), use of 5.6 at the start of 6.4, p. 458.
    The bounded open cover makes the variation locally finite.
    Since the approximating integral varifolds have density at
    least one, apply 5.4 with threshold one on each member of the
    cover. The weak limit has that same lower bound almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions cardinality reals ereal topology sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricDensities CompactFiniteCover PartialFunctionUP PartialFunctionBasic
  MeasureUP MeasureBasic MeasureIndexedCover NonnegativeSum MeasureAlmostUP MeasureAlmostBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalWeightRegularity AllardLocalIntegralDensity
  AllardCompactnessStatement AllardExtendedLimits AllardWeakDensityLowerBound
  AllardCompactnessLocalOpenBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma allard_measure_finite_on_compact_from_open_cover (R : realType) (X : topologicalType)
    (mu : set X -> \bar R) (G : nat -> set X) (K : set X) :
  is_measure mu -> compact K -> (forall i, open (G i)) -> K `<=` \bigcup_i G i ->
  (forall i, (mu (G i) < +oo)%E) -> (mu K < +oo)%E.
Proof.
move=> measure_mu compact_K open_G cover_G finite_G.
have [s _ cover_s] := @compact_open_finite_cover X nat setT G K compact_K (fun i _ => open_G i) cover_G.
have hs := @measure_indexed_cover R X nat mu measure_mu K [set` s] G
  (finite_set_countable (finite_fset s)) cover_s.
rewrite nonnegative_sum_finite in hs; last by move=> i _; exact: measure_nonnegative.
have finite_num i : mu (G i) \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)); exact: finite_G.
have sumE : (\sum_(i <- s) mu (G i))%E = (\sum_(i <- s) fine (mu (G i)))%:E.
  rewrite -sumEFin; apply: eq_bigr=> i _; exact: (esym (fineK (finite_num i))).
rewrite sumE in hs; exact: le_lt_trans hs (ltry _).
Qed.

Section CompactnessPositiveDensity.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (U : set X) (G : nat -> set X) (M : nat -> R).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variables (V_ : nat -> set L -> \bar R) (V : set L -> \bar R).
Local Notation mu v := (@local_varifold_weight R n k U v).
Local Notation eta v := (@allard_local_total_first_variation R n k U v).
Local Notation members := (@allard_6_4_set R n k U G M).

Theorem allard_6_4_positive_density :
  open U -> (forall i, open (G i)) -> (forall i, G i `<=` U) -> U = \bigcup_i G i ->
  (forall j, members (V_ j)) -> allard_local_varifold V ->
  (V_ : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L) ->
  [ /\ (forall j K, compact K -> K `<=` U -> (eta (V_ j) K < +oo)%E),
    (forall K, compact K -> K `<=` U -> (eta V K < +oo)%E),
    (forall i, (mu V (G i) + eta V (G i) <= (M i)%:E)%E) &
    measure_almost_everywhere_on (mu V) U [set a : X | (1 <= lower_metric_density k (mu V) a)%E] ].
Proof.
move=> open_U open_G G_U cover_G in_members is_V weak.
have integral_V_ j := (in_members j).1.
have is_V_ j := (integral_V_ j).1.
have weak_tests := (allard_2_6_2_b V_ V).1 weak.
have limit_bound i := @allard_6_4_local_open_bound R n k U V_ V (G i) (M i)
  open_U (open_G i) is_V_ is_V weak_tests (fun j => (in_members j).2 i).
have variation_bound v : allard_local_varifold v -> forall i,
    (mu v (G i) + eta v (G i) <= (M i)%:E)%E -> (eta v (G i) <= (M i)%:E)%E.
  move=> is_v i bound.
  apply: le_trans _ bound.
  by rewrite -[leLHS]add0e; apply: leeD (measure_nonnegative (allard_local_weight_is_measure is_v) _) (lexx _).
have finite v : allard_local_varifold v -> (forall i, (eta v (G i) <= (M i)%:E)%E) ->
    forall K, compact K -> K `<=` U -> (eta v K < +oo)%E.
  move=> is_v bounds K compact_K K_U.
  apply: (@allard_measure_finite_on_compact_from_open_cover R X (eta v) G K
    (allard_local_total_first_variation_is_measure is_v) compact_K open_G).
  - by rewrite -cover_G.
  - move=> i; exact: le_lt_trans (bounds i) (ltry _).
have eta_bound j i := variation_bound (V_ j) (is_V_ j) i ((in_members j).2 i).
have finite_V_ j := finite (V_ j) (is_V_ j) (eta_bound j).
have finite_V := finite V is_V (fun i => variation_bound V is_V i (limit_bound i)).
split=> //.
pose target := [set a : X | (1 <= lower_metric_density k (mu V) a)%E].
have lower i : measure_almost_everywhere_on (mu V) (G i) target.
  apply: (@allard_5_4_joint_sequence R n k U (G i) 1 V_ V (M i) open_U (open_G i) (G_U i) ltr01
    is_V_ is_V finite_V_ weak (fun j => eta_bound j i)).
  have zero j : mu (V_ j) (G i `&` (partial_function_preimage (metric_density k (mu (V_ j)))
      [set t | (t < 1%:E)%E])) = 0%E.
    apply: (measure_null_subset (allard_local_weight_is_measure (is_V_ j)) _
      (allard_local_3_5_1_c open_U (integral_V_ j)))=> a [_ [t [value below]]] [q [q0 graph_q]].
    have same := partial_function_single_valued value graph_q.
    have q_ge : (1%:E <= (q%:R : R)%:E)%E by rewrite lee_fin ler1n.
    change (is_true ((t < 1%:E)%E)) in below.
    rewrite same in below.
    by move: (lt_le_trans below q_ge); rewrite ltxx.
  under eq_fun do rewrite zero.
  apply/le_anti/andP; split.
  - apply: limn_esup_le=> c c0; exact: nearW (fun _ => ltW c0).
  - rewrite limn_esupE; apply: le_ereal_inf_tmp=> _ [N _ <-].
    by apply: ereal_sup_ubound; exists N=> //; exact: leqnn.
apply: (measure_null_subset (allard_local_weight_is_measure is_V) _
  (@measure_null_countable_union R X nat (mu V) (allard_local_weight_is_measure is_V)
    setT (fun i => G i `\` target) (countableP _) (fun i _ => lower i))).
move=> a [Ua not_good]; have [i _ Gi] : (\bigcup_j G j) a by rewrite -cover_G.
by exists i=> //; split.
Qed.

End CompactnessPositiveDensity.
