(** Isakov (1987), proof of Theorem 1, pp. 280–281. The
    measurable functions of the finite jet have a common compact
    subset of continuity where the approximate expansion holds. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner EuclideanMetricSeparability
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureSplit MeasureAlmostUP MeasureAlmostBasic
  RegularMeasureRestriction BorelRegularMeasureUP MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages PartialContinuityUP
  MetricDensities SymmetricMultiIndices SymmetricMultiIndexAddition.
From Isakov1987 Require Import ApproximateJet PolynomialSampling JetIndexBounds CompactJetSelection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactApproximateJet.
Variables (R : realType) (n m r : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation LM := (@euclidean_lebesgue_is_measure R n).
Local Notation M := (symmetric_multi_index n).
Local Notation degree := (@symmetric_multi_degree n).
Local Notation zero_index := (symmetric_multi_zero n).
Local Notation T := (@isakov_1_taylor_polynomial R n m r).
Variables (A : set X) (f : M -> X -> Y).
Local Notation bad f x e := ((A `\` [set x]) `&` [set y : X | e <
  N m (f zero_index y-T f zero_index x y)/(N n (y-x))^+r]).

Definition isakov_1_extended_coefficients (a : M) (x : X) : Y :=
  if ((degree a <= r)%N && (x \in A)) then f a x else 0.
Local Notation g := isakov_1_extended_coefficients.

Lemma isakov_1_extended_coefficients_agree (a : M) (x : X) :
  (degree a <= r)%N -> A x -> g a x = f a x.
Proof. by move=> a_small Ax; rewrite /g a_small (mem_set Ax). Qed.

Lemma isakov_1_taylor_agrees_on_domain (a : M) (x y : X) : A x -> T g a x y = T f a x y.
Proof.
move=> Ax; apply: eq_bigr=> b small.
rewrite isakov_1_extended_coefficients_agree //.
change (is_true ((degree (symmetric_multi_add a (isakov_1_multi_index b)) <= r)%N)).
by rewrite symmetric_multi_degree_add.
Qed.

Lemma isakov_1_extended_coefficient_measurable (a : M) :
  measure_measurable L A -> (L A < +oo)%E ->
  ((degree a <= r)%N -> is_measure_measurable_function (measure_restrict L A) (partial_function_total (f a))) ->
  is_measure_measurable_function L (partial_function_total (g a)).
Proof.
move=> measured_A finite_A measurable_f.
constructor; first by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true LM.
move=> U open_U; rewrite partial_function_total_preimage.
case small: (degree a <= r)%N; last first.
  have const : g a = fun _ => (0:Y) by apply: funext=> x; rewrite /g small.
  rewrite const; case: (pselect (U 0))=> U0.
  - have -> : (fun _ : X => (0:Y)) @^-1` U = setT by apply/seteqP; split.
    exact: measure_measurable_whole LM.
  - have -> : (fun _ : X => (0:Y)) @^-1` U = set0 by apply/seteqP; split.
    exact: measure_measurable_empty LM.
have measured : measure_measurable (measure_restrict L A) (f a @^-1` U).
  rewrite -partial_function_total_preimage.
  exact: (measurable_function_open_preimage (measurable_f small) open_U).
have regular_L := @borel_regular_is_regular R X L LM (@euclidean_lebesgue_borel_regular R n).
have [B [C [measured_B [C_not_A preimage_eq]]]] :=
  (@regular_measure_restriction_measurable_iff R X L LM regular_L A (f a @^-1` U) finite_A).1 measured.
have on_A : A `&` (g a @^-1` U) = A `&` B.
  apply/seteqP; split=> x [Ax Ux]; split=> //.
  - have in_preimage : (f a @^-1` U) x.
      by move: Ux; rewrite /preimage /mkset /= (isakov_1_extended_coefficients_agree small Ax).
    have alternative : (B x /\ A x) \/ C x by move: in_preimage; rewrite preimage_eq.
    case: alternative=> [[Bx _]|Cx]; first exact: Bx.
    exact: False_ind _ (C_not_A x Cx Ax).
  - have in_preimage : (f a @^-1` U) x by rewrite preimage_eq; left.
    by move: in_preimage; rewrite /preimage /mkset /= (isakov_1_extended_coefficients_agree small Ax).
have on_outside x : ~ A x -> g a x = 0 by move=> outside; rewrite /g small (negbTE (introT negP (fun Ax => outside (set_mem Ax)))).
have measured_on_A := @measure_measurable_intersection R X L LM A B measured_A measured_B.
case: (pselect (U 0))=> U0.
- have -> : g a @^-1` U = (A `&` B) `|` (~` A).
    apply/seteqP; split=> x.
    + move=> Ux; case: (pselect (A x))=> Ax; last by right.
      by left; rewrite -on_A.
    + move=> [in_A|outside]; first by move: in_A; rewrite -on_A=> -[_ Ux].
      by rewrite /preimage /mkset /= (on_outside x outside).
  exact: (@measure_measurable_union R X L LM _ _ measured_on_A (measure_measurable_complement measured_A)).
- have -> : g a @^-1` U = A `&` B.
    rewrite -on_A; apply/seteqP; split=> x; last by move=> [_ Ux].
    move=> Ux; split=> //; apply: contrapT=> outside; apply: U0.
    by move: Ux; rewrite /preimage /mkset /= (on_outside x outside).
  exact: measured_on_A.
Qed.

Theorem isakov_1_compact_approximate_jet (epsilon : R) :
  measure_measurable L A -> (L A < +oo)%E -> @isakov_1_jet_approximately_differentiable R n m r A f ->
  0 < epsilon -> exists K : set X,
    [ /\ compact K, K `<=` A, (L (A `\` K) < epsilon%:E)%E,
      (forall a, partial_function_continuous_on K (partial_function_total (g a))) &
      forall x, K x -> forall e, 0 < e ->
        partial_function_graph (metric_density n (measure_restrict L (bad g x e))) x 0%E ].
Proof.
move=> measured_A finite_A [measurable_f approx_f] epsilon0.
pose P := @isakov_lemma_1_degree_indices n r.
pose I := 'I_(#|P|).
pose index (i : I) := @isakov_1_multi_index n r (enum_val i).
pose good := [set x : X | forall e, 0 < e ->
  partial_function_graph (metric_density n (measure_restrict L (bad f x e))) x 0%E].
have [D [countable_D dense_D]] := @euclidean_metric_separable R m.
have measurable_g a : is_measure_measurable_function L (partial_function_total (g a)) :=
  @isakov_1_extended_coefficient_measurable a measured_A finite_A (measurable_f a).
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
- move=> x Kx e e0.
  have zero_degree : (degree zero_index <= r)%N by rewrite symmetric_multi_degree_zero leq0n.
  have value_y y Ay := @isakov_1_extended_coefficients_agree zero_index y zero_degree Ay.
  have taylor_y y := @isakov_1_taylor_agrees_on_domain zero_index x y (K_A x Kx).
  have -> : bad g x e = bad f x e.
    apply/seteqP; split=> y; move=> [[Ay different] above_error]; split=> //.
    + by move: above_error; rewrite /mkset /= (value_y y Ay) taylor_y.
    + by rewrite /mkset /= (value_y y Ay) taylor_y.
  exact: ((included x Kx).2 e e0).
Qed.

End CompactApproximateJet.
