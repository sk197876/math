(** Isakov (1987), proof of Theorem 1, pp. 281–282. Apply the
    all-radii Fubini selection to the exceptional Taylor increments
    together with the increments leaving the compact jet set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanBallVolume SymmetricMultiIndices
  ProductMeasure ProductSections MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction
  MeasureSplit MetricClosedBalls MetricDensities PositiveRadiusLimits PositiveRadiusLimitBounds
  PositiveRadiusFiniteApproximation ExtendedRealBounds PartialFunctionUP PartialContinuityUP PartialFunctionBasic.
From Isakov1987 Require Import ApproximateJet CompactTaylorRemainder UniformGoodSetsMeasurable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExceptionalIncrementUnion.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation LM := (euclidean_lebesgue_is_measure R n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation B t := (@metric_closed_ball R X (0%R:X) t).
Local Notation slice S x t := (product_vertical_section S x `&` B t).
Local Notation ratio S x t := ((L (slice S x t)/(omega * t^+n)%:E)%E).

Lemma isakov_1_exceptional_increment_union_zero (S T : set (X * X)) (x : X) :
  positive_radius_upper_limit (fun t => ratio S x t) = 0%E ->
  positive_radius_upper_limit (fun t => ratio T x t) = 0%E ->
  positive_radius_upper_limit (fun t => ratio (S `|` T) x t) = 0%E.
Proof.
move=> S_zero T_zero; apply/le_anti/andP; split.
- apply/lee_addgt0Pr=> e e0.
  have half0 : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
  have [d [d0 estimate_S]] := @positive_radius_upper_finite_approximation R (fun t => ratio S x t) 0 (e/2)
    (ltac:(by rewrite S_zero)) half0.
  have [d' [d'0 estimate_T]] := @positive_radius_upper_finite_approximation R (fun t => ratio T x t) 0 (e/2)
    (ltac:(by rewrite T_zero)) half0.
  have radius0 : 0 < Num.min d d' by rewrite lt_min d0 d'0.
  rewrite add0e; apply: (@positive_radius_upper_eventual_bound R (fun t => ratio (S `|` T) x t) e%:E _ radius0).
  move=> t /andP[t0]; rewrite lt_min=> /andP[td td'].
  have denom := @metric_ball_density_denominator_positive R n t t0.
  have bound_S := estimate_S t (andb_true_intro (conj t0 td)).
  have bound_T := estimate_T t (andb_true_intro (conj t0 td')).
  rewrite add0r inver (gt_eqF denom) lee_pdivrMr // -EFinM in bound_S.
  rewrite add0r inver (gt_eqF denom) lee_pdivrMr // -EFinM in bound_T.
  rewrite inver (gt_eqF denom) lee_pdivrMr // -EFinM.
  have -> : slice (S `|` T) x t = slice S x t `|` slice T x t.
    apply/seteqP; split=> z.
    - by move=> [[inside|inside] close]; [left | right].
    - by move=> [[inside close]|[inside close]]; split=> //; [left | right].
  have summed := leeD bound_S bound_T.
  have add_halves : e/2 * (omega*t^+n) + e/2 * (omega*t^+n) = e * (omega*t^+n).
    by rewrite [in RHS](splitr e); ring.
  rewrite -EFinD add_halves in summed.
  exact: le_trans (@measure_binary_cover R X L LM _ _ _ (subset_refl _)) summed.
- apply: le_trans _ (positive_radius_limits_ordered (fun t => ratio (S `|` T) x t)).
  apply: positive_radius_lower_nonnegative=> t t0.
  have denom := @metric_ball_density_denominator_positive R n t t0.
  rewrite inver (gt_eqF denom); apply: mule_ge0; first exact: (@measure_nonnegative R X L LM).
  by rewrite lee_fin invr_ge0 (ltW denom).
Qed.

End ExceptionalIncrementUnion.

Section UniformTaylorGoodSet.
Variables (R : realType) (n m r : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation LM := (euclidean_lebesgue_is_measure R n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation B t := (@metric_closed_ball R X (0%R:X) t).
Local Notation M := (symmetric_multi_index n).
Local Notation zero_index := ([ffun _ : 'I_n => 0%N]).
Local Notation P := (@isakov_1_taylor_polynomial R n m r).
Variables (A K D : set X) (f : M -> X -> Y).
Local Notation epsilon j := ((j.+1%:R : R)^-1).

Definition isakov_1_exceptional_taylor_increments (j : nat) : set (X * X) :=
  (@isakov_1_taylor_bad_increments R n m r K f (epsilon j)) `|` (@isakov_1_outside_compact_increments R n K).

Theorem isakov_1_uniform_taylor_good_set (c : R) (mass_cutoff : \bar R) :
  0 < c -> closed K -> measure_measurable L D -> (mass_cutoff < L D < +oo)%E ->
  D `<=` K -> K `<=` A ->
  (forall a, partial_function_continuous_on K (partial_function_total (f a))) ->
  (forall x, D x -> partial_function_graph (metric_density n (measure_restrict L (~` K))) x 0%E) ->
  (forall x e, D x -> 0 < e -> partial_function_graph (metric_density n (measure_restrict L
    ((A `\` [set x]) `&` [set y : X | e < N m (f zero_index y-P f zero_index x y)/(N n (y-x))^+r]))) x 0%E) ->
  exists F : set X, exists cutoff : nat -> nat,
    [ /\ measure_measurable L F, F `<=` D, (mass_cutoff <= L F)%E,
      (forall j, (cutoff j < cutoff j.+1)%N) &
      forall j x, F x -> forall t, 0 < t -> t < ((cutoff j).+1%:R)^-1 ->
        (L (product_vertical_section (isakov_1_exceptional_taylor_increments j) x `&` B t) <=
          (c * omega * t^+n)%:E)%E ].
Proof.
move=> c0 closed_K measured_D mass D_K K_A continuous_f density_K density_Taylor.
apply: (@isakov_1_choose_uniform_good_jet_set R n D isakov_1_exceptional_taylor_increments c mass_cutoff
  c0 measured_D mass).
- move=> j; apply: (@measure_measurable_union R [the choiceType of (X * X)%type] _
    (@product_measure_is_measure R X X _ _ LM LM)).
  + exact: isakov_1_taylor_bad_increments_measurable closed_K continuous_f.
  + exact: isakov_1_outside_compact_increments_measurable closed_K.
- move=> j x Dx; apply: isakov_1_exceptional_increment_union_zero.
  + have positive : 0 < epsilon j by rewrite invr_gt0 ltr0n.
    exact: (@isakov_1_bad_increments_zero_density R n m r K f A x (epsilon j) K_A positive
      (density_Taylor x (epsilon j) Dx positive)).
  + exact: isakov_1_outside_compact_increments_zero_density (density_K x Dx).
Qed.

End UniformTaylorGoodSet.
