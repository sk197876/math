(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 1.7.1, pp. 27–28,
    and 4.1.30, p. 388: the scalar
    coefficient of a vector on a unit line
    is its inner product with the unit vector.
    This supports real chart multiplicities without an
    integer or positivity assumption. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import TensorUP Bilinear InnerProductUP InnerNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [inner_unit_scalar_coefficient]: the one-dimensional
    coefficient computation from 1.7.1, pp. 27–28,
    applied to the source chart density in
    4.1.30, p. 388. Both its sign
    and its exact norm are retained. *)
Theorem inner_unit_scalar_coefficient (R:realType) (V:lmodType R)
    (B:V->V->R) (hB:is_inner_product B) (u xi:V):
  inner_norm hB u = 1->(exists c:R,xi=c*:u)->
  xi=(B xi u)*:u /\ `|B xi u|=inner_norm hB xi.
Proof.
move=>hUnit [c ->].
have hSquare:B u u = 1.
  by rewrite -(inner_norm_sqr hB) hUnit expr1n.
have hScalar : B (c *: u) u = c.
  rewrite (bilZl (inner_bilinear hB)) hSquare.
  change (c * 1 = c); exact: mulr1.
by rewrite hScalar inner_normZ hUnit mulr1; split.
Qed.
