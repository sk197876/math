(** Menne (2010), 2.1, pp. 373–374. The matching distance takes
    the least Euclidean length over permutations of the atoms.
    Composition of two optimal matchings gives the triangle inequality. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra perm boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities FiniteCoordinateNormOrder.
From Menne2010 Require Import MultiplePoints.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section MatchingMetric.
Variables (R : realType) (V : metricType R) (Q : nat).
Local Notation Atoms := (Q.-tuple V).
Local Notation Points := (menne_qpoint V Q).

Definition menne_matching_length (a b : Atoms) (p : 'S_Q) :=
  Num.sqrt (\sum_i (mdist (tnth a i) (tnth b (p i)))^+2).

Definition menne_optimal_matching (a b : Atoms) : 'S_Q :=
  Order.arg_min (disp := ring_display) (1%g : 'S_Q) predT
    (menne_matching_length a b).

Definition menne_tuple_distance (a b : Atoms) :=
  menne_matching_length a b (menne_optimal_matching a b).

Lemma menne_tuple_distance_le a b p :
  menne_tuple_distance a b <= menne_matching_length a b p.
Proof.
rewrite /menne_tuple_distance /menne_optimal_matching.
case: (@real_arg_minP R _ (1%g : 'S_Q) predT
  (menne_matching_length a b) isT (fun i _ => num_real _))=> k _ minimal.
exact: minimal p isT.
Qed.

Lemma menne_tuple_distance_ge0 a b : 0 <= menne_tuple_distance a b.
Proof. exact: sqrtr_ge0. Qed.

Lemma menne_tuple_distance_zero a b :
  menne_qpoint_of_tuple a = menne_qpoint_of_tuple b ->
  menne_tuple_distance a b = 0.
Proof.
move/menne_qpoint_of_tuple_perm=> [p hp].
have length_zero : menne_matching_length a b p = 0.
  rewrite /menne_matching_length big1 ?sqrtr0 // => i _.
  by rewrite hp mdistxx expr0n.
apply/eqP; rewrite eq_le menne_tuple_distance_ge0 andbT.
by rewrite -length_zero; apply: menne_tuple_distance_le.
Qed.

Lemma menne_tuple_distance_separates a b :
  menne_tuple_distance a b = 0 ->
  menne_qpoint_of_tuple a = menne_qpoint_of_tuple b.
Proof.
move=> distance_zero; apply/menne_qpoint_of_tuple_perm.
exists (menne_optimal_matching a b)=> i.
have distance_sq : menne_tuple_distance a b ^+ 2 = \sum_j
    mdist (tnth a j) (tnth b (menne_optimal_matching a b j)) ^+ 2.
  rewrite /menne_tuple_distance /menne_matching_length sqr_sqrtr //.
  by apply: sumr_ge0=> j _; exact: sqr_ge0.
have square_zero : \sum_j
    mdist (tnth a j) (tnth b (menne_optimal_matching a b j)) ^+ 2 = 0.
  by rewrite -distance_sq distance_zero expr0n.
apply: mdist_positivity; apply/eqP; rewrite -sqrf_eq0.
have term_zero := psumr_eq0P (fun j (_ : true) => sqr_ge0
  (mdist (tnth a j) (tnth b (menne_optimal_matching a b j)))) square_zero.
by rewrite (term_zero i isT).
Qed.

Local Lemma matching_length_inverse a b p :
  menne_matching_length a b p = menne_matching_length b a p^-1%g.
Proof.
rewrite /menne_matching_length; congr Num.sqrt.
rewrite [RHS](reindex_inj (@perm_inj _ p)).
by apply: eq_bigr=> i _; rewrite permK metric_sym.
Qed.

Lemma menne_tuple_distance_sym a b :
  menne_tuple_distance a b = menne_tuple_distance b a.
Proof.
suffices bound x y : menne_tuple_distance x y <= menne_tuple_distance y x.
  by apply/eqP; rewrite eq_le !bound.
rewrite {2}/menne_tuple_distance matching_length_inverse.
exact: menne_tuple_distance_le.
Qed.

Local Lemma matching_length_triangle a b c p q :
  menne_matching_length a c (p * q)%g
  <= menne_matching_length a b p + menne_matching_length b c q.
Proof.
pose d1 i := mdist (tnth a i) (tnth b (p i)).
pose d2 i := mdist (tnth b (p i)) (tnth c (q (p i))).
have bound i :
    0 <= mdist (tnth a i) (tnth c ((p * q)%g i)) <= d1 i + d2 i.
  by rewrite mdist_ge0 permM; exact: metric_triangle.
apply: le_trans (finite_nonnegative_coordinate_norm_mono bound) _.
have e : (\sum_i d2 i ^+ 2)
    = \sum_i mdist (tnth b i) (tnth c (q i)) ^+ 2.
  by rewrite [RHS](reindex_inj (@perm_inj _ p)).
rewrite /menne_matching_length -/d1 -e.
pose hB := @euclidean_inner_productP R Q.
pose x : R_n R Q := [ffun i => d1 i].
pose y : R_n R Q := [ffun i => d2 i].
have normE (z : R_n R Q) :
    inner_norm hB z = Num.sqrt (\sum_i (z i)^+2).
  apply: inner_norm_value; first exact: sqrtr_ge0.
  rewrite sqr_sqrtr; first by apply: eq_bigr=> i _; rewrite expr2.
  by apply: sumr_ge0=> i _; exact: sqr_ge0.
have e1 : (\sum_i (d1 i + d2 i)^+2) = \sum_i ((x + y) i)^+2.
  by apply: eq_bigr=> i _; rewrite /x /y !ffunE.
have e2 : (\sum_i (d1 i)^+2) = \sum_i (x i)^+2.
  by apply: eq_bigr=> i _; rewrite /x ffunE.
have e3 : (\sum_i (d2 i)^+2) = \sum_i (y i)^+2.
  by apply: eq_bigr=> i _; rewrite /y ffunE.
rewrite e1 e2 e3 -!normE.
exact: inner_norm_triangle.
Qed.

Lemma menne_tuple_distance_triangle a b c :
  menne_tuple_distance a c
  <= menne_tuple_distance a b + menne_tuple_distance b c.
Proof.
apply: le_trans (menne_tuple_distance_le a c _) _.
exact: matching_length_triangle.
Qed.

Definition menne_matching_distance (A B : Points) :=
  menne_tuple_distance (menne_qpoint_atoms A) (menne_qpoint_atoms B).

Theorem menne_matching_distanceE a b :
  menne_matching_distance (menne_qpoint_of_tuple a) (menne_qpoint_of_tuple b)
  = menne_tuple_distance a b.
Proof.
pose a' := menne_qpoint_atoms (menne_qpoint_of_tuple a).
pose b' := menne_qpoint_atoms (menne_qpoint_of_tuple b).
have zero_a : menne_tuple_distance a' a = 0
  by apply: menne_tuple_distance_zero; exact: menne_qpoint_atomsK.
have zero_b : menne_tuple_distance b' b = 0
  by apply: menne_tuple_distance_zero; exact: menne_qpoint_atomsK.
have same a0 a1 b0 : menne_tuple_distance a0 a1 = 0 ->
    menne_tuple_distance a0 b0 = menne_tuple_distance a1 b0.
  move=> zero; apply/eqP; rewrite eq_le; apply/andP; split.
  - by have := menne_tuple_distance_triangle a0 a1 b0; rewrite zero add0r.
  - by have := menne_tuple_distance_triangle a1 a0 b0;
      rewrite [menne_tuple_distance a1 a0]menne_tuple_distance_sym zero add0r.
change (menne_tuple_distance a' b' = menne_tuple_distance a b).
by rewrite (same _ _ _ zero_a) menne_tuple_distance_sym
  (same _ _ _ zero_b) menne_tuple_distance_sym.
Qed.

Lemma menne_matching_distancexx A : menne_matching_distance A A = 0.
Proof. exact: menne_tuple_distance_zero. Qed.

Lemma menne_matching_distance_separates A B :
  menne_matching_distance A B = 0 -> A = B.
Proof.
move/menne_tuple_distance_separates.
by rewrite !menne_qpoint_atomsK.
Qed.

Lemma menne_matching_distance_sym A B :
  menne_matching_distance A B = menne_matching_distance B A.
Proof. exact: menne_tuple_distance_sym. Qed.

Lemma menne_matching_distance_triangle A B C :
  menne_matching_distance A C <= menne_matching_distance A B
    + menne_matching_distance B C.
Proof. exact: menne_tuple_distance_triangle. Qed.

Lemma menne_matching_distance_repeated (x y : V) :
  menne_matching_distance (menne_repeated_point Q x)
    (menne_repeated_point Q y)
  = Num.sqrt (Q%:R : R) * mdist x y.
Proof.
rewrite /menne_repeated_point menne_matching_distanceE
  /menne_tuple_distance /menne_matching_length.
under eq_bigr do rewrite !tnth_mktuple.
rewrite sumr_const card_ord.
rewrite -[mdist x y ^+ 2 *+ Q]mulr_natr [mdist x y ^+ 2 * _]mulrC.
by rewrite sqrtrM ?ler0n // sqrtr_sqr ger0_norm ?mdist_ge0.
Qed.

End MatchingMetric.

Definition menne_multiple_point_space (R : realType) (V : metricType R)
    (Q : nat) : Type :=
  menne_qpoint V Q.

Section MultiplePointMetric.
Variables (R : realType) (V : metricType R) (Q : nat).
Local Notation M := (menne_multiple_point_space V Q).
HB.instance Definition _ := gen_eqMixin M.
HB.instance Definition _ := gen_choiceMixin M.
HB.instance Definition _ := isMetric.Build R M
  (@menne_matching_distancexx R V Q)
  (@menne_matching_distance_separates R V Q)
  (@menne_matching_distance_sym R V Q)
  (fun y x z => @menne_matching_distance_triangle R V Q x y z).
End MultiplePointMetric.
