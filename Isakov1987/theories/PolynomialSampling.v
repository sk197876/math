(** Isakov (1987), Lemma 1, pp. 283–284 of the English translation.
    Index the coordinate monomials of total degree at most r and
    bound each coefficient by the largest sampled absolute value. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm EuclideanCoordinateMetric UnitSphereSpace EuclideanLebesgueDimensions
  CoveringFamilyUP MetricClosedBalls.
From Isakov1987 Require Import MonomialEvaluationRows LensSampling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PolynomialSampling.
Variables (R : realType) (n r : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation ball := (@metric_open_ball R X).
Local Notation lens e := (ball (0:X) 1 `&` ball e 1).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation A := {ffun 'I_n -> 'I_r.+1}.
Definition isakov_lemma_1_degree_indices : pred A := fun a => ((\sum_i (a i : nat)) <= r)%N.
Local Notation P := isakov_lemma_1_degree_indices.
Local Notation d := #|P|.
Local Notation C := (R_n R d).
Local Notation exponent := (@enum_val [the finType of A] P).

Definition isakov_lemma_1_polynomial_value (c : C) (x : X) : R :=
  \sum_(j < d) c j * \prod_i x i ^+ (exponent j i).
Local Notation value := isakov_lemma_1_polynomial_value.

Theorem isakov_lemma_1_polynomial_sampling :
  exists q M : R, 0 < q /\ 0 < M /\
    forall e S gamma, @euclidean_unit_sphere_set R n e -> 0 <= gamma < q ->
      (L (lens e `\` S) <= gamma%:E * L (lens e))%E ->
      exists points : 'I_d -> X,
        (forall j, (lens e `&` S) (points j)) /\
        forall (c : C) (j : 'I_d), `|c j| <= M * \big[Order.max/0]_i `|value c (points i)|.
Proof.
have [q [M [q0 [M0 sample]]]] := @isakov_lemma_1_lens_sampling R n r d exponent
  (@enum_val_inj [the finType of A] P).
exists q, M; split=> //; split=> // e S gamma ge range exceptional.
have [points [inside bound]] := sample e S gamma ge range exceptional.
exists points; split; first exact: inside.
move=> c j.
pose B := \big[Order.max/0]_i `|value c (points i)|.
have B0 : 0 <= B.
  rewrite /B; apply: (big_ind (fun z : R => 0 <= z)); first exact: lexx.
  - by move=> a b a0 _; rewrite le_max a0.
  - by move=> i _; exact: normr_ge0.
have samples i : `|@euclidean_inner_product R d c
    (@isakov_lemma_1_monomial_row R n r d exponent (points i))| <= B.
  rewrite isakov_lemma_1_monomial_row_value -/(value c (points i)).
  exact: (le_bigmax 0 (fun j => `|value c (points j)|) i).
exact: le_trans (@euclidean_coordinate_norm_bound R d j c) (bound c B B0 samples).
Qed.

End PolynomialSampling.
