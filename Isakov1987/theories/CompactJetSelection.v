(** Isakov (1987), proof of Theorem 1, pp. 280–281 of the
    English translation. Use Lusin's theorem for the finitely many
    coefficient functions on the common set of good points. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology lra.
From Federer Require Import MeasureUP MeasureBasic MeasureFiniteClosure MeasureFiniteUnionBound
  MeasureAlmostUP PartialFunctionUP PartialContinuityUP MeasurableFunctionUP
  RadonMeasureUP RadonCompactApproximation LusinRadon StieltjesContinuityPoints.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactJetSelection.
Variables (R : realType) (X : topologicalType) (Y : metricType R) (I : finType).
Variable mu : set X -> \bar R.
Variables (A good : set X) (D : set Y).
Variable f : I -> partial_function X Y.

Theorem isakov_1_compact_good_jet (epsilon : R) :
  is_measure mu -> is_radon_measure mu -> countable D -> dense D ->
  measure_measurable mu A -> (mu A < +oo)%E ->
  measure_almost_everywhere_on mu A good ->
  (forall j, is_measure_measurable_function mu (f j)) -> 0 < epsilon ->
  exists K : set X, compact K /\ K `<=` A `&` good /\ (mu (A `\` K) < epsilon%:E)%E /\
  forall j, partial_function_continuous_on K (f j).
Proof.
move=> is_mu radon_mu countable_D dense_D measured_A finite_A good_ae measurable_f eps0.
pose E := A `&` good.
have E_A : E `<=` A by move=> x [Ax _].
have split_E : A `\` E = A `\` good.
  apply/seteqP; split=> x [Ax absent]; split=> // Gx.
  - exact: absent (conj Ax Gx).
  - exact: absent Gx.2.
have null_A : mu (A `\` E) = 0%E by rewrite split_E.
have difference : A `\` (A `\` good) = E.
  apply/seteqP; split=> x; first by move=> [Ax off]; split=> //; apply: contrapT=> nG; exact: off (conj Ax nG).
  by move=> [Ax Gx]; split=> // [[]].
have measured_E : measure_measurable mu E.
  rewrite -difference.
  exact: (@measure_measurable_difference R X mu is_mu A (A `\` good) measured_A
    (@measure_null_measurable R X mu is_mu (A `\` good) good_ae)).
have finite_E : (mu E < +oo)%E := le_lt_trans (measure_mono is_mu E_A) finite_A.
have half0 : 0 < epsilon/2 by rewrite divr_gt0 ?ltr0n.
have [C [compact_C [C_E C_error]]] := @radon_compact_approximation R X mu is_mu radon_mu E (epsilon/2)
  measured_E finite_E half0.
pose tolerance := epsilon/(2*(#|I|.+1%:R)).
have tolerance0 : 0 < tolerance by rewrite /tolerance divr_gt0 ?mulr_gt0 ?ltr0n.
have [K_j selected] := choice (fun j => @lusin_radon R X Y mu is_mu radon_mu D E (f j) tolerance
  countable_D dense_D (measurable_f j) measured_E finite_E tolerance0).
pose K := C `&` \bigcap_j K_j j.
have closed_cap : closed (\bigcap_j K_j j).
  apply: closed_bigI=> j _.
  exact: compact_closed (radon_hausdorff radon_mu) (selected j).1.
have K_E : K `<=` E by move=> x [Cx _]; exact: C_E.
exists K; split; first exact: compact_closedI compact_C closed_cap.
split; first exact: K_E.
split; last first.
  move=> j; apply: (@partial_continuity_subset X Y K (K_j j) (f j)); last exact: (selected j).2.2.2.
  by move=> x [_ in_cap]; exact: in_cap j Logic.I.
have missing_E : E `\` K `<=` (E `\` C) `|` (\bigcup_j (E `\` K_j j)).
  move=> x [Ex off_K]; case: (pselect (C x))=> Cx; last by left.
  right.
  have [j nKj] : exists j, ~ K_j j x.
    apply: contrapT=> none; apply: off_K; split=> // j _; apply: contrapT=> nKj; by apply: none; exists j.
  by exists j; split.
have sum_bound : (mu (\bigcup_j (E `\` K_j j)) <= (#|I|%:R*tolerance)%:E)%E.
  apply: le_trans (measure_finite_union_bound (fun j => E `\` K_j j) is_mu) _.
  have -> : (#|I|%:R*tolerance)%:E = \sum_(j : I) tolerance%:E.
    by rewrite sumEFin sumr_const cardT mulr_natl.
  apply: lee_sum=> j _; exact: ltW (selected j).2.2.1.
have tolerance_bound : #|I|%:R*tolerance <= epsilon/2.
  have den0 : 0 < (#|I|.+1%:R:R) by rewrite ltr0n.
  have order : (#|I|%:R:R) <= #|I|.+1%:R by rewrite ler_nat leqnSn.
  rewrite /tolerance mulrA ler_pdivrMr ?mulr_gt0 ?ltr0n //.
  have halve : (epsilon/2)*2 = epsilon by rewrite divfK.
  rewrite [epsilon / 2 * _]mulrA halve [epsilon * _]mulrC.
  exact: (@ler_wpM2r R _ (ltW eps0) _ _ order).
have E_error : (mu (E `\` K) < epsilon%:E)%E.
  apply: le_lt_trans (measure_mono is_mu missing_E) _.
  apply: le_lt_trans (measure_union_le _ _ is_mu) _.
  have half_bound := le_trans sum_bound (ltac:(by rewrite lee_fin; exact: tolerance_bound) :
    ((#|I|%:R*tolerance)%:E <= (epsilon/2)%:E)%E).
  have finite_union : mu (\bigcup_j (E `\` K_j j)) \is a fin_num.
    rewrite ge0_fin_numE; last exact: (@measure_nonnegative R X mu is_mu).
    exact: le_lt_trans half_bound (ltry _).
  have total : ((epsilon/2)%:E + (epsilon/2)%:E = epsilon%:E)%E.
    by rewrite -EFinD -(splitr epsilon).
  by move: (lte_leD finite_union C_error half_bound); rewrite total.
have missing_A : A `\` K `<=` (A `\` E) `|` (E `\` K).
  by move=> x [Ax nK]; case: (pselect (E x))=> Ex; [right|left]; split.
apply: le_lt_trans (measure_mono is_mu missing_A) _.
apply: le_lt_trans (measure_union_le _ _ is_mu) _.
by rewrite null_A add0e.
Qed.

End CompactJetSelection.
