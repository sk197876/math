(** Menne (2012), Lemma 3.14 (approximation by Q_Q(R^{n−m}) valued
    functions), pp. 16–17, parts (1)–(4). The file contains the statement
    [menne2012_3_14_statement]; the proof of Lemma 5.7 uses it as a
    hypothesis.

    Lemma 3.14 restates Menne (2010), Lemma 3.15, in the notation of
    5.7: the data, B, A, A(x), X_1, X_2, N and f are those of 5.7 (see
    Lemma57Statement.v), with the additional hypothesis
    δ_5 ≤ (2γ(m)m)^{−m}/α(m). It asserts: (1) L^m(N) = 0; (2) A and B are
    Borel sets and q[A ∩ spt ‖V‖] ⊂ B(0, h − δ_4 r); (3) f is
    Lipschitzian with Lip f ≤ L; (4) for L^m almost all x ∈ X_1, f is
    approximately strongly affinely approximable at x and
    Tan^m(‖V‖, (x, y)) = Tan(graph_Q ap A f(x), (x, y)) ∈ G(n, m) for
    (x, y) ∈ graph_Q f. Its proof in the paper refers to the statement
    of Menne (2010), 3.15, and to the last paragraph of the proof of
    3.15(1)(2), where the sets Y and Z equal X_1 and X_2.

    Relation to Menne (2010), ApproximationStatement.v. The proposition
    [menne_3_15_statement] asserts the existence of some L^m measurable Y
    and some f : Y → Q_Q(R^{n−m}) with (1)–(7) of Menne (2010), 3.15. It
    does not identify Y with X_1, and it does not assert L^m(N) = 0. Parts
    (1), (3) and (4) of 3.14 concern X_1 itself; they follow from the
    proof of Menne (2010), 3.15, not from its statement. Lemma 3.14 is
    therefore stated here from its own source.

    Representation and divergences. As in Lemma57Statement.v, with
    k = n − m. As in [menne_3_15_statement], the number γ(m) of Menne
    (2010), 3.3, is replaced by a parameter γ > 0 with the inequality of
    3.3 in codimension k ([menne_3_3_isoperimetric_property]); Menne's
    lemma is the instance γ = γ(m) once γ(m) is known to be finite. Part
    (2) carries the correction (b) of Lemma57Statement.v. Parts (5) and
    (6), which concern the set H, are not stated: the proof of 5.7(1)–(7)
    does not use them. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm Hom MetricClosedBalls MeasureUP EuclideanBallVolume TopologicalBorel
  EuclideanLebesgueDimensions MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MatchingMetric MultilayerStatements DensityLowerBoundStatement
  ApproximationStatement.
From Menne2012 Require Import Lemma57Statement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Lemma314Statement.
Variable R : realType.
Local Notation E m k := (R_n R (m + k)).
Local Notation G m k := (projection_grassmann R (m + k) m).
Local Notation Loc m k W :=
  (@metric_subset R (grassmann_bundle R (m + k) m)
    (@grassmann_bundle_point R (m + k) m @^-1` W)).
Local Notation omega m := (euclidean_unit_ball_volume R m).
Local Notation QQ k Q := (menne_multiple_point_space
  (inner_metric_space (@euclidean_inner_productP R k)) Q).

(** Source for [menne2012_3_14_conclusion]: Menne (2012), Lemma
    3.14(1)–(4), pp. 16–17, for the data of 5.7 and a map f with the
    requirement of 3.14; (2) with the correction (b) of
    Lemma57Statement.v. Definition of the conclusion. *)
Definition menne2012_3_14_conclusion (Q m k : nat) (L delta4 : R)
    (r : R) (h : \bar R) (T : G m k) (p : Hom (E m k) (R_n R m)) (q : Hom (E m k) (R_n R k))
    (V : set (Loc m k (menne_ball_union (menne_cylinder T 0 r h) (2 * r))) -> \bar R)
    (delta : R) (f : R_n R m -> QQ k Q) : Prop :=
  let C := menne_cylinder T 0 r h in
  let U := menne_ball_union C (2 * r) in
  let mu := local_varifold_weight V in
  let variation := @allard_local_total_first_variation R (m + k) m U V in
  let B := menne_3_15_bad_set mu variation (menne_local_tilt T V) C r delta in
  let A := C `\` B in
  let X1 := menne2012_X1 mu p A r Q in
  [/\ @euclidean_lebesgue_measure R m (menne2012_N mu p A r Q) = 0%E,
    [/\ borel_set A, borel_set B & menne2012_height_bound mu q A h (delta4 * r)],
    menne2012_lipschitz_bound X1 f L &
    menne2012_tangent_property mu p q X1 f].

(** Source for [menne2012_3_14_statement]: Menne (2012), Lemma
    3.14(1)–(4), pp. 16–17, with the parameter γ in place of γ(m) and the
    correction of (2) described in the header. Statement. *)
Definition menne2012_3_14_statement : Prop :=
  forall (m k Q : nat) (gamma L M delta1 delta2 delta3 delta4 delta5 : R),
    (0 < m)%N -> (0 < k)%N -> (0 < Q)%N -> 0 < gamma ->
    menne_3_3_isoperimetric_property m k gamma -> 0 < L -> 1 <= M ->
    0 < delta1 <= 1 -> 0 < delta2 <= 1 -> 0 < delta3 <= 1 -> 0 < delta4 <= 1 ->
    0 < delta5 <= 1 -> delta5 <= ((2 * gamma * m%:R)^-1) ^+ m / omega m ->
  exists epsilon : R, 0 < epsilon /\
  forall (r : R) (h : \bar R) (T : G m k) (p : Hom (E m k) (R_n R m))
      (q : Hom (E m k) (R_n R k))
      (V : set (Loc m k (menne_ball_union (menne_cylinder T 0 r h) (2 * r))) -> \bar R)
      (delta : R) (f : R_n R m -> QQ k Q),
    menne2012_5_7_hypotheses (m + k) Q M delta1 delta2 delta3 delta4 epsilon p q V delta ->
    menne2012_f_requirement (local_varifold_weight V) p q
      (menne_cylinder T 0 r h `\` menne_3_15_bad_set (local_varifold_weight V)
        (@allard_local_total_first_variation R (m + k) m
          (menne_ball_union (menne_cylinder T 0 r h) (2 * r)) V)
        (menne_local_tilt T V) (menne_cylinder T 0 r h) r delta) r f ->
    menne2012_3_14_conclusion L delta4 p q V delta f.

End Lemma314Statement.
