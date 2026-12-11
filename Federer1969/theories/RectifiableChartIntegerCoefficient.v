(** Federer (1969), 4.1.28, p. 386,
    implication (4) to (3): the
    signed scalar coefficient on an
    injective chart is an integer.
    Reuse the independently specified chart
    coefficient and its exact norm from
    the preceding tangent-line argument. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import ModuleQuotient Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLinearMaps
  ExteriorGrading ExteriorNorm AssociatedSubspace VitaliNonmeasurableSet
  RectifiableChartPullbackAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [real_natural_absolute_integer]:
    the elementary signed-integer inference in
    the multiplicity decomposition of 4.1.28,
    p. 386. Zero is included. *)
Lemma real_natural_absolute_integer (R : realType) (a : R) (q : nat) :
  `|a| = q%:R -> @real_integers R a.
Proof.
move=> hAbsolute; case: (leP 0 a) => hA.
- exists (Posz q).
  by rewrite ger0_norm // in hAbsolute.
- exists (- Posz q)%Z; rewrite mulrNz.
  rewrite ler0_norm ?ltW // in hAbsolute.
  have hNegation := congr1 -%R hAbsolute.
  by rewrite opprK in hNegation.
Qed.

(** Source for [rectifiable_chart_integer_coefficient]:
    the original positive integer Euclidean
    length in 4.1.28(4), p. 385,
    becomes a signed integer on each
    unit chart line in the proof
    on p. 386. No Jacobian bound
    replaces the exact coefficient identity. *)
Theorem rectifiable_chart_integer_coefficient (R : realType) m n
    (D : Hom (R_n R m) (R_n R n))
    (xi : exterior_power (R_n R n) m) (q : nat) :
  injective D ->
  (xi != 0 -> simple xi /\ [set v | FedererSimple.T xi v] = range D) ->
  @exterior_norm R (euclidean_two_nonzero R) (R_n R n)
    (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m xi = q%:R ->
  @real_integers R (rectifiable_chart_scalar_coefficient D xi).
Proof.
move=> hInjective hTangent hIntegerNorm.
have [_ hAbsolute] := rectifiable_chart_scalar_reconstruction hInjective hTangent.
apply: real_natural_absolute_integer.
exact: eq_trans hAbsolute hIntegerNorm.
Qed.
