(** Federer (1969), 4.1.31, pp. 390–391:
    compare the nonnegative component multiplicity
    with the signed unit coefficient
    in the local Gauss–Green computation.
    The preceding nonnegative overlap theorem
    applies after absorbing a negative
    sign into the original orienting field. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces EuclideanSubmanifoldUP HausdorffMeasure
  SubmanifoldOrientationUP SubmanifoldOrientationBasic SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationActionScale SubmanifoldOrientationWeightedUniqueness.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SignedCoefficientUniqueness.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Hypothesis hPositive : (0<m)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Variables zeta eta : BT -> VT.
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Hypothesis hFinite : forall K : set XT, compact K -> K `<=` U ->
  (@hausdorff_measure R XT m (B `&` K)< +oo)%E.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m B zeta.
Hypothesis hEta : @is_submanifold_orienting_field R h2 n m B eta.
Variables S T : @current_space R h2 n U hU m.
Hypothesis hS : @is_submanifold_orientation_current R h2 n m U hU B zeta S.
Hypothesis hT : @is_submanifold_orientation_current R h2 n m U hU B eta T.

(** Source for [submanifold_orientation_signed_coefficient_unique]:
    the coefficient comparison used in
    4.1.31, p. 391. The supporting
    absolute-value version retains any signed
    second coefficient, including zero.
    Positive degree permits the literal
    opposite orienting field. Only the
    original local Hausdorff finiteness is used. *)
Theorem submanifold_orientation_signed_coefficient_unique (p q : R) :
  0<=p -> p*:S=q*:T -> B !=set0 -> p=`|q|.
Proof.
move=>hP hEqual hNonempty.
case: (lerP 0 q)=>hQ.
- rewrite (ger0_norm hQ).
  exact: (@submanifold_orientation_nonnegative_coefficient_unique R h2 n m U hU B
    zeta eta hBU hB hFinite hZeta hEta S T hS hT p q hP hQ hEqual hNonempty).
- pose opposite := fun b : BT=>-eta b.
  have hOrientation := @submanifold_orienting_field_opposite R h2 n m B eta
    hPositive hEta.
  have hAction := @submanifold_orientation_current_action_scale R h2 n m U hU B
    eta T (-1) hT.
  have hFields : (fun b=>(-1:R)*:eta b)=opposite.
    apply: funext=>b; by rewrite scaleN1r.
  rewrite hFields scaleN1r in hAction.
  have hNegative : 0<= -q by rewrite oppr_ge0; exact: ltW hQ.
  have hOppositeEquality : p*:S=(-q)*:(-T).
    by rewrite scalerN scaleNr opprK.
  rewrite (ler0_norm (ltW hQ)).
  exact: (@submanifold_orientation_nonnegative_coefficient_unique R h2 n m U hU B
    zeta opposite hBU hB hFinite hZeta hOrientation S (-T) hS hAction
    p (-q) hP hNegative hOppositeEquality hNonempty).
Qed.

(** Source for [submanifold_unit_signed_coefficient_unique]:
    comparison with the actual plus-or-minus-one
    face current gives multiplicity one,
    4.1.31, p. 391. Nonemptiness of
    the compared section is explicit;
    no coefficient is inferred on
    an empty manifold. *)
Theorem submanifold_unit_signed_coefficient_unique (p q : R) :
  0<=p -> (q= 1 \/ q= -1) -> p*:S=q*:T -> B !=set0 -> p= 1.
Proof.
move=>hP hQ hEqual hNonempty.
have h := @submanifold_orientation_signed_coefficient_unique p q hP hEqual hNonempty.
case: hQ=>hq; by rewrite hq ?normrN normr1 in h.
Qed.
End SignedCoefficientUniqueness.
