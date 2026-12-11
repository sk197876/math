(** Federer (1969), 4.5.5, pp. 477–478. An exterior normal is
    determined by the two Lebesgue zero-density halfspace errors. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerMetric BilinearNegation
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction
  MetricDensities MetricDensityZeroUnions PartialFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenExteriorNormal.
Variable R : realType.
Variable n : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation zero_at E a :=
  (partial_function_graph (metric_density n (measure_restrict Leb E)) a 0%E).

(** Source for [gauss_green_exterior_halfspace]: the positive side of
    the oriented hyperplane through a in 4.5.5, p. 477. *)
Definition gauss_green_exterior_halfspace (a u : R_n R n) : set X :=
  [set x : X | 0 < ip (x - a) u].

(** Source for [gauss_green_interior_halfspace]: the negative side of
    the oriented hyperplane through a in 4.5.5, p. 477. *)
Definition gauss_green_interior_halfspace (a u : R_n R n) : set X :=
  [set x : X | ip (x - a) u < 0].

Local Notation P a u := (gauss_green_exterior_halfspace a u).
Local Notation Q a u := (gauss_green_interior_halfspace a u).

(** Source for [is_gauss_green_exterior_normal]: Federer 4.5.5, p. 477.
    The vector has unit length and the two errors have n-density zero. *)
Definition is_gauss_green_exterior_normal (A : set X) (a u : R_n R n) :=
  N u = 1 /\ zero_at (P a u `&` A) a /\ zero_at (Q a u `\` A) a.

(** Source for [gauss_green_exterior_normal_nested]: between the two
    nested level sets with the same normal, all intermediate levels
    have that normal, as in Federer 4.5.9(17), p. 490. *)
Lemma gauss_green_exterior_normal_nested (A B C : set X) a u :
  A `<=` B -> B `<=` C ->
  is_gauss_green_exterior_normal A a u ->
  is_gauss_green_exterior_normal C a u ->
  is_gauss_green_exterior_normal B a u.
Proof.
move=> hAB hBC [hu [_ hA]] [_ [hC _]].
split; first exact hu.
split.
- apply: (metric_restricted_density_zero_subset hm _ hC).
  by move=> x [hx hB]; split; [exact hx|exact: hBC x hB].
apply: (metric_restricted_density_zero_subset hm _ hA).
by move=> x [hx hB]; split; [exact hx|exact: contra_not (hAB x) hB].
Qed.

(** Source for [gauss_green_exterior_normal_complement]: complementing
    the characteristic set reverses the normal in 4.5.5, p. 477. *)
Lemma gauss_green_exterior_normal_complement (A : set X) a u :
  is_gauss_green_exterior_normal A a u ->
  is_gauss_green_exterior_normal (~` A) a (-u).
Proof.
move=> [hu [hP hQ]]; split; first by rewrite inner_normN.
have eP : P a (-u) = Q a u.
  apply/seteqP; split=> x;
    rewrite /gauss_green_exterior_halfspace /gauss_green_interior_halfspace /=
      (bilNr (@euclidean_inner_bilinear R n)) oppr_gt0; exact: id.
have eQ : Q a (-u) = P a u.
  apply/seteqP; split=> x;
    rewrite /gauss_green_exterior_halfspace /gauss_green_interior_halfspace /=
      (bilNr (@euclidean_inner_bilinear R n)) oppr_lt0; exact: id.
rewrite eP eQ; split; first exact hQ.
have e : P a u `\` (~` A) = P a u `&` A.
  apply/seteqP; split=> x [hx hAx]; split=> //.
  exact: contrapT hAx.
by rewrite e.
Qed.
End GaussGreenExteriorNormal.
