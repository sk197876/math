(** Menne (2010), proof of Theorem 2.5(2), p. 376.
    Match each sheet to its own affine approximation. The
    intersection of finitely many sets of density one provides
    the approximate limit of the multivalued remainder. *)
From mathcomp Require Import all_boot all_order all_algebra perm boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness RealMetricBackground
  EuclideanLebesgueDimensions CenteredBallRelations EuclideanApproximateContext
  PartialFunctionUP MeasureSetDensity LocalZeroDensity EuclideanZeroDensityUnion
  EuclideanFiniteZeroDensity ApproximateDifferentialUP
  ApproximateDifferentialRemainder FiniteCoordinateNormOrder.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SheetAffineApproximation.
Variables (R : realType) (n m Q : nat).
Local Notation X := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R n)].
Local Notation Y := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R m)].
Local Notation M := (menne_multiple_point_space Y Q).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation V := (@centered_closed_ball_relation R X).

Local Lemma matching_bound (a b : Q.-tuple Y) d :
  0 <= d -> (forall i, mdist (tnth a i) (tnth b i) <= d) ->
  menne_matching_distance (menne_qpoint_of_tuple a)
    (menne_qpoint_of_tuple b) <= Num.sqrt (Q%:R : R) * d.
Proof.
move=> hd h.
rewrite menne_matching_distanceE.
apply: le_trans (menne_tuple_distance_le a b (1%g : 'S_Q)) _.
rewrite /menne_matching_length.
have bound i : 0 <= mdist (tnth a i) (tnth b ((1%g : 'S_Q) i)) <= d.
  by rewrite perm1 mdist_ge0; exact: h.
apply: le_trans (finite_nonnegative_coordinate_norm_mono bound) _.
rewrite sumr_const card_ord -[d^+2 *+ Q]mulr_natr [d^+2 * _]mulrC.
by rewrite sqrtrM ?ler0n // sqrtr_sqr ger0_norm.
Qed.

Theorem menne_affine_model_from_sheets
    (D : set X) (f : X -> M) (a : X)
    (D_i : 'I_Q -> set X) (f_i : 'I_Q -> X -> Y)
    (L_i : 'I_Q -> Hom (R_n R n) (R_n R m)) :
  D a ->
  partial_function_graph (measure_set_density mu V
    (~` [set x | D x /\ x != a])) a 0%E ->
  (forall i, has_approximate_differential NY (D_i i) (f_i i) a (L_i i)) ->
  (forall x, D x -> (forall i, D_i i x) ->
    f x = menne_qpoint_of_tuple [tuple f_i i x | i < Q]) ->
  menne_approximate_affine_model D f a
    (menne_affine_multiple_point (fun i => f_i i a) L_i).
Proof.
move=> ha hD hdiff hf; split=> // W hW.
have [e he small_W] :=
  (metricType_numDomainType.nbhs_mdistP (0 : real_line_metric R) W).1 hW.
pose c := Num.sqrt (Q%:R : R).
have hc : 0 <= c := sqrtr_ge0 _.
pose d := e / (1 + c).
have hden : 0 < 1 + c by rewrite ltr_pwDl.
have hd : 0 < d by rewrite /d divr_gt0.
pose A_i i := approximate_remainder_good_points NY (D_i i) (f_i i) a
  (L_i i) d.
have exceptional_i i : partial_function_graph
    (measure_set_density mu V (~` A_i i)) a 0%E.
  exact: (approximate_remainder_exceptional_density
    (inner_norm_real_norm (@euclidean_inner_productP R m)) (hdiff i) hd).
have exceptional := euclidean_zero_density_union hD
  (euclidean_finite_union_density_zero exceptional_i).
apply: (@local_zero_density_mono R X mu V _ _
  setT a (euclidean_approximate_context R n) openT I _ exceptional).
move=> x _ hbad.
case: (pselect (D x /\ x != a))=> [[hx hne]|outside]; last by left.
case: (pselect (exists i, ~ A_i i x))=> [[i hi]|all_good].
  by right; exists i.
have good i : A_i i x.
  by apply: contrapT=> hnot; apply: all_good; exists i.
exfalso; apply: hbad.
have hNX : 0 < NX (x-a) by rewrite inner_norm_gt0 subr_eq0.
have hcoord i : mdist (f_i i x) (f_i i a + L_i i (x-a)) <= d * NX (x-a).
  rewrite inner_metric_distanceE -inner_norm_topologyE opprD addrA.
  exact: ltW (good i).2.2.
have hbound : menne_matching_distance (f x)
    (menne_affine_multiple_point (fun i => f_i i a) L_i (x-a))
    <= c * (d * NX (x-a)).
  rewrite (hf x hx (fun i => (good i).1)) /menne_affine_multiple_point.
  apply: matching_bound; first exact: mulr_ge0 (ltW hd) (ltW hNX).
  by move=> i; rewrite !tnth_mktuple.
pose q := menne_matching_distance (f x)
  (menne_affine_multiple_point (fun i => f_i i a) L_i (x-a)) / NX (x-a).
exists (q : real_line_metric R); split; first by split.
apply: small_W.
change (`|0-q| < e); rewrite sub0r normrN ger0_norm; last first.
  exact: divr_ge0 (menne_tuple_distance_ge0 _ _) (ltW hNX).
rewrite /q ltr_pdivrMr //.
apply: le_lt_trans hbound _.
have scale : c * d < e.
  rewrite /d mulrA [c*e]mulrC ltr_pdivrMr //.
  by rewrite mulrDr mulr1 ltrDr.
by rewrite mulrA ltr_pM2r.
Qed.

End SheetAffineApproximation.
