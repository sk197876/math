(** Allard (1972), 3.5, p. 431, for M = U an open subset of R^n;
    blueprint al:3.5. The part over a compact set C ⊆ U of an integral
    varifold in U is an integral varifold in R^n. If
    V = Σ_i c_i v(E_i) with E_i ⊆ U, the part over C is Σ_i c_i v(E_i ∩ C).
    The tangent planes of E_i and E_i ∩ C agree at H^k almost all points
    of E_i ∩ C: the part of E_i outside a compact neighbourhood K of C
    in U has zero density at the points of C, and the part of E_i ∩ K
    outside C has zero density at H^k almost all points of E_i ∩ C by
    Federer 2.10.19(4) and 3.2.16. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness MetricSubsetBackground MeasureUP MeasureBasic MeasureSplit
  MeasurePushforward
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure MeasureRestriction BorelRegularMeasureUP
  TopologicalBorel HausdorffMeasure HausdorffClosedCoverAgreement RectifiableSetUP
  MeasureRectifiableSubset
  MetricClosedBalls MetricDensities MetricDensityZero PartialFunctionUP NonnegativeSum
  MeasureApproximateTangentUP RestrictedApproximateTangent FiniteMeasurableTangentRestriction.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardRectifiableSeries AllardSetVarifold AllardLocalVarifolds AllardRadialSmoothLocalisation
  AllardCompactnessStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardLocalIntegralCut.
Variables (R : realType) (n k : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation HK := (@hausdorff_measure R X k).
Local Notation NX := (inner_norm_real_norm P).
Local Notation tau := (@approximate_tangent_plane R n k).
Local Notation cone mu x := (measure_approximate_tangent_cone NX mu k x).

(** A measure restricted to a set without points near a has density zero
    at a. *)
Local Lemma restricted_density_far (A : set X) (a : X) (d : R) :
  0 < d -> (forall x, mdist a x < d -> ~ A x) ->
  partial_function_graph (metric_density k (measure_restrict HK A)) a 0%E.
Proof.
move=> d0 far.
have measure_H := @hausdorff_measure_is_measure R X k.
have measure_A := measure_restrict_is_measure measure_H A.
apply/(metric_density_zero_iff_upper_zero k a measure_A).
apply/(metric_upper_density_zero_iff_small k a measure_A)=> e e0.
exists d; split=> // r /andP [r0 rd].
rewrite /metric_ball_density /measure_restrict.
have -> : A `&` metric_closed_ball a r = set0.
  apply/seteqP; split=> x // [Ax ball_x].
  by apply: (far x _ Ax); exact: le_lt_trans ball_x rd.
by rewrite (measure_empty measure_H) mul0e lee_fin ltW.
Qed.

(** Source for [allard_tangent_plane_compact_part]: Federer 2.10.19(4),
    p. 181, and 3.2.16, p. 252: if E is H^k measurable, C ⊆ int K, K is
    H^k measurable and H^k(E ∩ K) < ∞, then
    Tan^k(H^k⌞(E ∩ C), x) = Tan^k(H^k⌞E, x) for H^k almost all
    x ∈ E ∩ C. Supporting lemma. *)
Lemma allard_tangent_plane_compact_part (E C K : set X) :
  measure_measurable HK E -> measure_measurable HK C -> measure_measurable HK K ->
  C `<=` interior K -> (HK (E `&` K) < +oo)%E ->
  measure_almost_everywhere_on HK (E `&` C)
    [set x | forall S, partial_function_graph (tau (measure_restrict HK (E `&` C))) x S <->
      partial_function_graph (tau (measure_restrict HK E)) x S].
Proof.
move=> measurable_E measurable_C measurable_K C_K finite.
have measure_H := @hausdorff_measure_is_measure R X k.
have C_sub_K : C `<=` K by move=> x /C_K; exact: interior_subset.
have measurable_EC := measure_measurable_intersection measure_H measurable_E measurable_C.
have measurable_EK := measure_measurable_intersection measure_H measurable_E measurable_K.
have EC_EK : E `&` C `<=` E `&` K by move=> x [Ex Cx]; split; last exact: C_sub_K.
have equal_K := @finite_measurable_subset_approximate_tangent_equal R k n (E `&` K) (E `&` C)
  measurable_EK measurable_EC EC_EK finite.
apply: (measure_null_subset measure_H _ equal_K)=> x [[Ex Cx] different]; split=> //.
move=> same; apply: different=> S.
have far : partial_function_graph (metric_density k (measure_restrict HK (E `\` (E `&` K)))) x 0%E.
  have [d d0 ball_K] : exists2 d : R, 0 < d & forall y, mdist x y < d -> K y.
    have /nbhs_ballP [d d0 ball_sub] := C_K x Cx.
    by exists d=> // y xy; apply: ball_sub; rewrite -ball_normE /= -inner_metric_distanceE.
  apply: (restricted_density_far d0)=> y xy [Ey outside].
  by apply: outside; split; last exact: ball_K y xy.
have EK_E : E `&` K `<=` E by move=> y [].
have equal_E := @restricted_approximate_tangent_equal R _ _ NX k HK (E `&` K) E x
  measure_H EK_E far.
rewrite !approximate_tangent_planeE.
by rewrite same equal_E.
Qed.

Local Notation L U := (@metric_subset R GB (pi @^-1` U)).

(** Allard 3.5, p. 431. A measurable part within a compact
    neighbourhood restricts each carrier in the series. In
    particular the individual restricted carriers have finite
    Hausdorff measure, as needed in the proof of 6.3. *)
Lemma allard_local_base_cut_integral_series (U : set X) (V : set (L U) -> \bar R)
    (C K : set X) (c : nat -> nat) (E : nat -> set X) :
  compact K -> K `<=` U -> C `<=` interior K -> measure_measurable HK C ->
  (forall i, E i `<=` U) -> (forall i, measure_measurable HK (E i)) ->
  (forall i F, compact F -> F `<=` U -> is_measure_m_rectifiable HK k (E i `&` F)) ->
  (forall A, V A = nonnegative_sum [set: nat] (fun i =>
    (c i)%:R%:E * set_varifold (E i) ((set_val : L U -> GB) @` A))%E) ->
  [ /\ (forall i, is_measure_m_rectifiable HK k (E i `&` C)),
    (forall i, measure_measurable HK (E i `&` C)) &
    forall A, allard_local_base_cut V C A = nonnegative_sum [set: nat]
      (fun i => (c i)%:R%:E * set_varifold (E i `&` C) A)%E ].
Proof.
move=> compact_K K_U C_int measurable_C E_U measurable_E rect_E decomposition.
have measure_H := @hausdorff_measure_is_measure R X k.
have measurable_K : measure_measurable HK K.
  exact: (borel_regular_borel_measurable measure_H (@hausdorff_measure_borel_regular R X k)
    (closed_borel_set (compact_closed (@metric_hausdorff R X) compact_K))).
have rectifiable_K i := rect_E i K compact_K K_U.
split.
- move=> i; apply: measure_rectifiable_subset (rectifiable_K i)=> x [Ex Cx]; split=> //.
  exact: interior_subset (C_int x Cx).
- move=> i; exact (@measure_measurable_intersection R X HK measure_H (E i) C (measurable_E i) measurable_C).
move=> A.
rewrite /allard_local_base_cut /allard_local_compact_cut /measure_pushforward /measure_restrict.
rewrite decomposition; congr (nonnegative_sum _ _); apply: funext=> i; congr (_ * _)%E.
have tangent := allard_tangent_plane_compact_part (measurable_E i) measurable_C measurable_K
  C_int (rectifiable_K i).2.
pose N := (E i `&` C) `\` [set x | forall S,
  partial_function_graph (tau (measure_restrict HK (E i `&` C))) x S <->
  partial_function_graph (tau (measure_restrict HK (E i))) x S].
rewrite /set_varifold.
set Pset := set_varifold_preimage _ _.
set Qset := set_varifold_preimage _ _.
have P_sub : Pset `<=` Qset `|` N.
  move=> x [Ex [S [tangent_E [w [Cw Aw] wx]]]].
  have Cx : C x.
    by change (C (pi (set_val w))) in Cw; rewrite wx in Cw.
  case: (pselect (forall S, partial_function_graph (tau (measure_restrict HK (E i `&` C))) x S <->
    partial_function_graph (tau (measure_restrict HK (E i))) x S))=> agree; last by right.
  left; split; first by split.
  by exists S; split; [exact/agree | rewrite -wx].
have Q_sub : Qset `<=` Pset `|` N.
  move=> x [[Ex Cx] [S [tangent_C Ax]]].
  case: (pselect (forall S, partial_function_graph (tau (measure_restrict HK (E i `&` C))) x S <->
    partial_function_graph (tau (measure_restrict HK (E i))) x S))=> agree; last by right.
  left; split=> //; exists S; split; first exact/agree.
  have Ux : (pi @^-1` U) (x, S) by exact: E_U i x Ex.
  by exists (SigSub (mem_set Ux)).
have null_N : HK N = 0%E := tangent.
have P_le := measure_binary_cover measure_H P_sub.
have Q_le := measure_binary_cover measure_H Q_sub.
rewrite null_N adde0 in P_le; rewrite null_N adde0 in Q_le.
by apply/le_anti/andP; split.
Qed.

(** Source for [allard_local_integral_cut]: Allard 3.5, p. 431, with
    M = U; blueprint al:3.5: if V ∈ IV_k(U) and C ⊆ U is compact, then
    the part of V over C, A ↦ V(A ∩ π^{-1}[C]), belongs to IV_k(R^n).
    Supporting lemma. *)
Theorem allard_local_integral_cut (U : set X) (V : set (L U) -> \bar R) (C : set X) :
  open U -> compact C -> C `<=` U -> @is_local_integral_varifold R n k U V ->
  is_integral_varifold (@allard_local_base_cut R n k U V C).
Proof.
move=> open_U compact_C C_U [is_V [c [E [c0 E_U measurable_E rect_E decomposition]]]].
have [chi [Dchi [H [K [M0 [[open_H [C_H one_H]] [compact_K [K_U off_K]] _ _ _]]]]]] :=
  @allard_radial_smooth_localisation R n U C open_U compact_C C_U.
have H_K : H `<=` K.
  move=> x Hx; apply: contrapT=> outside.
  by have := (off_K x outside).1; rewrite (one_H x Hx)=> /eqP; rewrite oner_eq0.
have C_int : C `<=` interior K.
  by move=> x Cx; exact: (filterS H_K (open_nbhs_nbhs (conj open_H (C_H x Cx)))).
have measure_H := @hausdorff_measure_is_measure R X k.
have regular_H := @hausdorff_measure_borel_regular R X k.
have measurable_C : measure_measurable HK C.
  exact: (borel_regular_borel_measurable measure_H regular_H
    (closed_borel_set (compact_closed (@metric_hausdorff R X) compact_C))).
have [rectifiable_C measurable_EC restricted_series] := @allard_local_base_cut_integral_series U V C K c E
  compact_K K_U C_int measurable_C E_U measurable_E rect_E decomposition.
have locrect_EC i : @is_locally_rectifiable_set R n k (E i `&` C).
  split; first exact: measurable_EC.
  move=> J _; apply: measure_rectifiable_subset (rectifiable_C i).
  by move=> x [].
split; first exact: allard_local_base_cut_varifold is_V compact_C C_U.
exists c, (fun i => E i `&` C), (fun i => @set_varifold R n k (E i `&` C)); split=> // i.
exact: set_varifold_set_varifold (locrect_EC i).
Qed.

End AllardLocalIntegralCut.
