(** Federer (1969), 4.1.31, p. 389:
    reversing an orienting field gives another
    orientation; two such fields have the
    two possible signs at each point.
    Reuse 1.6.1, p. 24, for
    the common exterior line and the
    existing norm-topology operations for continuity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  NormMetricScaleContinuity InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading ExteriorNorm AssociatedSubspace
  SimpleElementary SimpleProportionality CurrentCoefficientNorms
  TangentConeUP SubmanifoldOrientationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section OrientationBasic.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].

(** Source for [submanifold_orienting_value_nonzero]: the
    unit field values in 4.1.31,
    p. 389, are nonzero, as required
    by the preceding associated-subspace theorem. *)
Lemma submanifold_orienting_value_nonzero (zeta : BT -> VT) :
  @is_submanifold_orienting_field R h2 n m B zeta ->
  forall b, zeta b != 0.
Proof.
move=> hZeta b; apply/eqP => hZero.
have hUnit := submanifold_orienting_unit hZeta b.
move: hUnit; rewrite hZero exterior_norm_zero => /eqP.
by rewrite eq_sym oner_eq0.
Qed.

(** Source for [submanifold_orienting_field_opposite]: the
    first immediate assertion of 4.1.31,
    p. 389: if ζ orients B,
    so does -ζ. The printed positive
    degree is retained for literal simplicity. *)
Theorem submanifold_orienting_field_opposite (zeta : BT -> VT) :
  (0<m)%N -> @is_submanifold_orienting_field R h2 n m B zeta ->
  @is_submanifold_orienting_field R h2 n m B (fun b => -zeta b).
Proof.
move=> hM hZeta; constructor.
- have hScale := @real_norm_metric_scale_continuous R V
    (@current_vector_mass R h2 n m) hVN (-1).
  have hEqual : (fun b : BT => (-zeta b : VT)) =
      (fun v : VT => ((-1)*:v : VT)) \o zeta.
    apply: funext => b; by rewrite /= scaleN1r.
  rewrite hEqual; move=> b.
  exact (@continuous_comp BT VT VT zeta (fun v:VT=>(-1)*:v) b
    (@submanifold_orienting_continuous R h2 n m B zeta hZeta b) (hScale (zeta b))).
- move=> b; rewrite -scaleN1r.
  exact: simple_scale hM (submanifold_orienting_simple hZeta b).
- move=> b; rewrite -scaleN1r exterior_norm_scale normrN normr1 mul1r.
  exact: submanifold_orienting_unit hZeta b.
- move=> b.
  have hSign : (-1 : R) != 0 by rewrite oppr_eq0 oner_eq0.
  have hEqual : [set v | FedererSimple.T (-zeta b) v] =
      [set v | FedererSimple.T (zeta b) v].
    apply: funext => v; apply: propext; rewrite -scaleN1r.
    exact: associated_scale_nonzero _ hSign v.
  exact: eq_trans (submanifold_orienting_tangent hZeta b) (esym hEqual).
Qed.

(** Source for [submanifold_orienting_pointwise_sign]: the
    pointwise two-sign consequence used before
    the connected assertion in 4.1.31,
    p. 389. Unit length fixes the
    proportionality factor supplied by 1.6.1,
    p. 24, to plus or minus one. *)
Theorem submanifold_orienting_pointwise_sign (zeta eta : BT -> VT) :
  @is_submanifold_orienting_field R h2 n m B zeta ->
  @is_submanifold_orienting_field R h2 n m B eta ->
  forall b, eta b = zeta b \/ eta b = -zeta b.
Proof.
move=> hZeta hEta b.
have hZetaNonzero := submanifold_orienting_value_nonzero hZeta b.
have hEtaNonzero := submanifold_orienting_value_nonzero hEta b.
have hAssociated : forall v, FedererSimple.T (eta b) v <-> FedererSimple.T (zeta b) v.
  have hEqual := eq_trans (esym (submanifold_orienting_tangent hEta b))
    (submanifold_orienting_tangent hZeta b).
  change (forall v, [set w | FedererSimple.T (eta b) w] v <->
    [set w | FedererSimple.T (zeta b) w] v).
  by move=> v; rewrite hEqual.
have [c [hC hValue]] := (@simple_associated_equal R h2 X m (eta b) (zeta b)
  hEtaNonzero hZetaNonzero (submanifold_orienting_simple hZeta b)).1 hAssociated.
have hAbsolute : `|c| = 1.
  have hUnit := submanifold_orienting_unit hEta b.
  by rewrite hValue exterior_norm_scale (submanifold_orienting_unit hZeta b) mulr1 in hUnit.
case: (lerP 0 c) => hSign.
- have hOne : c = 1 by rewrite -(ger0_norm hSign).
  left; by rewrite hValue hOne scale1r.
- have hNegative : -c = 1 by rewrite -(ler0_norm (ltW hSign)).
  have hMinus := congr1 (fun r : R => -r) hNegative.
  rewrite opprK in hMinus.
  right; by rewrite hValue hMinus scaleN1r.
Qed.
End OrientationBasic.
