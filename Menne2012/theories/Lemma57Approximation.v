(** Menne (2012), Lemma 5.7, choice of constants and the proof of (1) (2)
    (4) (5), p. 30, as far as it rests on 3.14. The number ε of 5.7 is
    chosen not larger than ε_{3.14}(m, n, Q, L, M, δ_1, …, δ_5) for every
    m ∈ P with m < n; after replacing δ_5 by a smaller number one can
    assume δ_5 ≤ (2γ(m)m)^{−m}/α(m) ("Choice of constants"). Then
    L^m(N) = 0, part (2), part (4) and part (5) of 5.7 are parts (1), (2),
    (3) and (4) of 3.14.

    The number γ(m) of Menne (2010), 3.3, enters through the hypothesis
    [menne2012_isoperimetric_constants]: for every m, k ∈ P there is some
    γ > 0 with the inequality of 3.3 in codimension k, as in
    Lemma314Statement.v. A finite minimum over m < n replaces Menne's
    infimum. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm Hom MetricClosedBalls MeasureUP EuclideanBallVolume TopologicalBorel
  EuclideanLebesgueDimensions MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MatchingMetric MultilayerStatements DensityLowerBoundStatement
  ApproximationStatement.
From Menne2012 Require Import Lemma57Statement Lemma314Statement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UniformEpsilon.
Variable R : realType.

(** Source for [menne2012_uniform_epsilon]: Menne (2012), proof of 5.7,
    p. 30, "not larger than the infimum of the following numbers
    corresponding to m ∈ P with m < n": a positive number below finitely
    many positive thresholds. Supporting lemma. *)
Lemma menne2012_uniform_epsilon (n : nat) (P : nat -> R -> Prop) :
  (forall m, (0 < m)%N -> (m < n)%N ->
    exists2 e, 0 < e & forall e', 0 < e' <= e -> P m e') ->
  exists2 e, 0 < e & forall m e', (0 < m)%N -> (m < n)%N -> 0 < e' <= e -> P m e'.
Proof.
move=> threshold.
suff [e e_pos he] : exists2 e, 0 < e &
    forall N, (N <= n)%N -> forall m e', (0 < m)%N -> (m < N)%N -> 0 < e' <= e -> P m e'.
  by exists e=> // m e'; exact: he n (leqnn n) m e'.
elim: n threshold=> [|n IH] threshold.
  by exists 1=> // N; rewrite leqn0=> /eqP -> m e' _; rewrite ltn0.
have [e1 e1_pos he1] := IH (fun m m_pos m_lt => threshold m m_pos (ltnW m_lt)).
have [e2 e2_pos he2] : exists2 e, 0 < e &
    forall e', 0 < e' <= e -> (0 < n)%N -> P n e'.
  case: (posnP n)=> [->|n_pos]; first by exists 1=> // e' _; rewrite ltnn.
  have [e2 e2_pos he2] := threshold n n_pos (ltnSn n).
  by exists e2=> // e' he' _; exact: he2.
exists (Num.min e1 e2); first by rewrite lt_min e1_pos e2_pos.
move=> N N_le m e' m_pos m_lt /andP [e'_pos e'_le].
move: e'_le; rewrite le_min=> /andP [e'_e1 e'_e2].
have [m_n|] := ltnP m n.
  by apply: (he1 n (leqnn n))=> //; rewrite e'_pos.
rewrite leq_eqVlt=> /orP [/eqP n_m|n_m]; last first.
  by move: (leq_trans m_lt N_le); rewrite ltnS leqNgt n_m.
by rewrite -n_m; apply: he2; rewrite ?e'_pos // n_m.
Qed.

End UniformEpsilon.

Section Lemma57Approximation.
Variable R : realType.
Local Notation E m k := (R_n R (m + k)).
Local Notation G m k := (projection_grassmann R (m + k) m).
Local Notation Loc m k W :=
  (@metric_subset R (grassmann_bundle R (m + k) m)
    (@grassmann_bundle_point R (m + k) m @^-1` W)).
Local Notation omega m := (euclidean_unit_ball_volume R m).
Local Notation QQ k Q := (menne_multiple_point_space
  (inner_metric_space (@euclidean_inner_productP R k)) Q).

(** Source for [menne2012_isoperimetric_constants]: Menne (2010), 3.3,
    p. 380, and Menne (2012), 3.4 and 3.14: for all m, k ∈ P some γ > 0
    satisfies the inequality of 3.3 for rectifiable m varifolds in
    R^{m+k}; γ(m) is the least such number once it is finite. Definition
    of the hypothesis. *)
Definition menne2012_isoperimetric_constants : Prop :=
  forall m k : nat, (0 < m)%N -> (0 < k)%N ->
    exists2 gamma : R, 0 < gamma & menne_3_3_isoperimetric_property m k gamma.

(** Source for [menne2012_5_7_hypotheses_mono]: Menne (2012), proof of
    5.7, p. 30, "δ satisfies the same inequalities as ε": the hypotheses
    of 5.7 for ε imply those for every larger number and for n = m + k.
    Supporting lemma. *)
Lemma menne2012_5_7_hypotheses_mono (n Q m k : nat)
    (M delta1 delta2 delta3 delta4 e e' r : R) (h : \bar R) (T : G m k)
    (p : Hom (E m k) (R_n R m)) (q : Hom (E m k) (R_n R k))
    (V : set (Loc m k (menne_ball_union (menne_cylinder T 0 r h) (2 * r))) -> \bar R)
    (delta : R) :
  e <= e' ->
  menne2012_5_7_hypotheses n Q M delta1 delta2 delta3 delta4 e p q V delta ->
  menne2012_5_7_hypotheses (m + k) Q M delta1 delta2 delta3 delta4 e' p q V delta.
Proof.
move=> e_e' [[m_pos k_pos _ r_pos h_pos] proj vari masses /andP [d_pos d_e]].
by split=> //; rewrite d_pos (le_trans d_e e_e').
Qed.

(** Source for [menne2012_5_7_choice_3_14]: Menne (2012), proof of 5.7,
    p. 30, choice of constants and proof of (1) (2) (4) (5): ε is not
    larger than ε_{3.14}(m, n, Q, L, M, δ_1, δ_2, δ_3, δ_4, δ_5) for every
    m < n, after δ_5 is decreased to at most (2γ(m)m)^{−m}/α(m); hence the
    conclusions (1)–(4) of 3.14 hold for every δ with 0 < δ ≤ ε. Proof
    step. *)
Theorem menne2012_5_7_choice_3_14 :
  menne2012_3_14_statement R -> menne2012_isoperimetric_constants ->
  forall (n Q : nat) (L M delta1 delta2 delta3 delta4 delta5 : R),
    (0 < n)%N -> (0 < Q)%N -> 0 < L -> 1 <= M ->
    0 < delta1 <= 1 -> 0 < delta2 <= 1 -> 0 < delta3 <= 1 -> 0 < delta4 <= 1 ->
    0 < delta5 <= 1 ->
  exists2 epsilon : R, 0 < epsilon &
  forall (m k : nat) (r : R) (h : \bar R) (T : G m k) (p : Hom (E m k) (R_n R m))
      (q : Hom (E m k) (R_n R k))
      (V : set (Loc m k (menne_ball_union (menne_cylinder T 0 r h) (2 * r))) -> \bar R)
      (delta : R) (f : R_n R m -> QQ k Q),
    menne2012_5_7_hypotheses n Q M delta1 delta2 delta3 delta4 epsilon p q V delta ->
    menne2012_f_requirement (local_varifold_weight V) p q
      (menne_cylinder T 0 r h `\` menne_3_15_bad_set (local_varifold_weight V)
        (@allard_local_total_first_variation R (m + k) m
          (menne_ball_union (menne_cylinder T 0 r h) (2 * r)) V)
        (menne_local_tilt T V) (menne_cylinder T 0 r h) r delta) r f ->
    menne2012_3_14_conclusion L delta4 p q V delta f.
Proof.
move=> approximation isoperimetric n Q L M delta1 delta2 delta3 delta4 delta5
  n_pos Q_pos L_pos M_ge1 hd1 hd2 hd3 hd4 /andP [d5_pos d5_le1].
pose P (m : nat) (e : R) := forall k (r : R) (h : \bar R) (T : G m k)
    (p : Hom (E m k) (R_n R m)) (q : Hom (E m k) (R_n R k))
    (V : set (Loc m k (menne_ball_union (menne_cylinder T 0 r h) (2 * r))) -> \bar R)
    (delta : R) (f : R_n R m -> QQ k Q),
  menne2012_5_7_hypotheses n Q M delta1 delta2 delta3 delta4 e p q V delta ->
  menne2012_f_requirement (local_varifold_weight V) p q
    (menne_cylinder T 0 r h `\` menne_3_15_bad_set (local_varifold_weight V)
      (@allard_local_total_first_variation R (m + k) m
        (menne_ball_union (menne_cylinder T 0 r h) (2 * r)) V)
      (menne_local_tilt T V) (menne_cylinder T 0 r h) r delta) r f ->
  menne2012_3_14_conclusion L delta4 p q V delta f.
have [e e_pos he] : exists2 e, 0 < e &
    forall m e', (0 < m)%N -> (m < n)%N -> 0 < e' <= e -> P m e'.
  apply: menne2012_uniform_epsilon=> m m_pos m_lt.
  pose k := (n - m)%N.
  have k_pos : (0 < k)%N by rewrite subn_gt0.
  have [gamma gamma_pos iso] := isoperimetric m k m_pos k_pos.
  pose bound := ((2 * gamma * m%:R)^-1) ^+ m / omega m.
  have omega_pos : 0 < omega m := (euclidean_unit_ball_volumeE R m).2.
  have bound_pos : 0 < bound.
    by rewrite divr_gt0 // exprn_gt0 // invr_gt0 !mulr_gt0 // ltr0n.
  pose delta5' := Num.min delta5 bound.
  have d5'_pos : 0 < delta5' by rewrite lt_min d5_pos bound_pos.
  have d5'_le1 : delta5' <= 1 by rewrite ge_min d5_le1.
  have d5'_bound : delta5' <= bound by rewrite ge_min lexx orbT.
  have [e [e_pos he]] := approximation m k Q gamma L M delta1 delta2 delta3 delta4 delta5'
    m_pos k_pos Q_pos gamma_pos iso L_pos M_ge1 hd1 hd2 hd3 hd4
    (introT andP (conj d5'_pos d5'_le1)) d5'_bound.
  exists e=> // e' /andP [_ e'_e] k' r h T p q V delta f hyp requirement.
  have k'_eq : k' = k.
    by case: hyp=> [[_ _ /eqP sum_n _ _] _ _ _ _]; rewrite /k -(eqP sum_n) addKn.
  subst k'; apply: he=> //.
  exact: menne2012_5_7_hypotheses_mono e'_e hyp.
exists e=> // m k r h T p q V delta f hyp requirement.
have [[m_pos k_pos sum_n _ _] _ _ _ /andP [d_pos d_e]] := hyp.
have m_lt : (m < n)%N by rewrite -sum_n -[X in (X < _)%N]addn0 ltn_add2l.
by apply: (he m e)=> //; rewrite e_pos lexx.
Qed.

(** Source for [menne2012_5_7_4_of]: Menne (2012), Lemma 5.7(4), p. 28:
    the function f is Lipschitzian with Lip f ≤ L; its proof, p. 30, takes
    it from 3.14(3). The remaining hypotheses of 5.7 are those of
    [menne2012_5_7_hypotheses]. Direct formalisation of 5.7(4), conditional
    on 3.14 and on the isoperimetric constants. *)
Theorem menne2012_5_7_4_of :
  menne2012_3_14_statement R -> menne2012_isoperimetric_constants ->
  forall (n Q : nat) (L M delta1 delta2 delta3 delta4 delta5 : R),
    (0 < n)%N -> (0 < Q)%N -> 0 < L -> 1 <= M ->
    0 < delta1 <= 1 -> 0 < delta2 <= 1 -> 0 < delta3 <= 1 -> 0 < delta4 <= 1 ->
    0 < delta5 <= 1 ->
  exists2 epsilon : R, 0 < epsilon &
  forall (m k : nat) (r : R) (h : \bar R) (T : G m k) (p : Hom (E m k) (R_n R m))
      (q : Hom (E m k) (R_n R k))
      (V : set (Loc m k (menne_ball_union (menne_cylinder T 0 r h) (2 * r))) -> \bar R)
      (delta : R) (f : R_n R m -> QQ k Q),
    let C := menne_cylinder T 0 r h in
    let mu := local_varifold_weight V in
    let B := menne_3_15_bad_set mu
      (@allard_local_total_first_variation R (m + k) m (menne_ball_union C (2 * r)) V)
      (menne_local_tilt T V) C r delta in
    menne2012_5_7_hypotheses n Q M delta1 delta2 delta3 delta4 epsilon p q V delta ->
    menne2012_f_requirement mu p q (C `\` B) r f ->
    menne2012_lipschitz_bound (menne2012_X1 mu p (C `\` B) r Q) f L.
Proof.
move=> approximation isoperimetric n Q L M delta1 delta2 delta3 delta4 delta5
  n_pos Q_pos L_pos M_ge1 hd1 hd2 hd3 hd4 hd5.
have [e e_pos he] := menne2012_5_7_choice_3_14 approximation isoperimetric
  n_pos Q_pos L_pos M_ge1 hd1 hd2 hd3 hd4 hd5.
exists e=> // m k r h T p q V delta f C mu B hyp requirement.
by have [_ _ lipschitz _] := he m k r h T p q V delta f hyp requirement.
Qed.

End Lemma57Approximation.
