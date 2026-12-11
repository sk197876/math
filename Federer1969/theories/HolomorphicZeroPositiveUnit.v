(** Federer (1969), 4.2.29, p. 434. The original degree-zero
    simple vector is the empty paired product with positive
    coefficient one, including in dimension zero. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals.
From Federer Require Import ScalarRestriction ComplexScalarSealed
  ExteriorGrading SimpleVectors SimpleZeroDegree ComplexPairedVectors
  ComplexSimpleVectors ComplexOrientation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [holomorphic_zero_simple_positive]: the positive
    orientation of the regular locus in dimension zero in Federer
    4.2.29, p. 434, using its literal definition in 1.6.6. *)
Lemma holomorphic_zero_simple_positive (R : realType)
    (V : lmodType (ComplexScalars.C R))
    (x : exterior_power (restricted_space (ComplexScalars.embed R) V) 0) :
  simple x -> @positive_complex_vector R V 0 x.
Proof.
move=> hx.
pose VR := restricted_space (ComplexScalars.embed R) V.
pose v : 'I_0 -> V := fun _ => 0.
have hPair := @paired_complex_vector_simple R V 0 v.
have e : x = paired_complex_vector v.
  by rewrite ((simple_zero_iff x).1 hx) ((simple_zero_iff _).1 hPair).
have hx0 : x != 0.
  rewrite (simple_zero_iff x).1 //.
  exact: (@scalar_mvector_nonzero R VR 1 (@oner_neq0 R)).
have hComp : component_val x = 1 *: component_val (paired_complex_vector v).
  by rewrite e scale1r.
split.
- exact: (@paired_representation_complex R V 0 x hx0 hx 0 v 1
    (erefl 0%N) (@oner_neq0 R) hComp).
exists 0%N, v, 1; exact: conj (erefl 0%N) (conj ltr01 hComp).
Qed.
