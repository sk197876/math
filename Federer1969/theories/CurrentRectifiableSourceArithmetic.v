(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 388:
    finite sums and differences of chart-density
    currents retain their exact original Hausdorff integrals
    on U. These adapters use the earlier
    scalar integral arithmetic and actual current linearity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  AlternatingPairing CurrentSpaces CurrentRectifiableSourceUP CurrentPointEvaluation
  MeasureUP MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  FiniteSignedRealIntegral LatticeL1ApproximationLaws HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Section SourceArithmetic.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X := (R_n R n).
Local Notation V := (exterior_power X m).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation H := (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).
Local Notation action := (@current_value R h2 n U hU m).
Local Notation ev := (@current_test_value R h2 n U hU m).
Local Notation Source := (@is_current_rectifiable_source R h2 n m U hU).

(** Source for [current_rectifiable_source_zero_action]: the empty
    chart prefix in 4.1.30, p. 388,
    has zero density and zero current. *)
Lemma current_rectifiable_source_zero_action:Source (fun _=>0:V) (0:C).
Proof.
move=>phi.
have hEq:(fun x=>pairing (0:V) (ev phi x))=(fun _=>0:R).
  apply:funext=>x;by rewrite /pairing linear0.
rewrite hEq linear0 hom_zeroE.
exact (@real_total_zero_integral R X H hH).
Qed.

(** Source for [current_rectifiable_source_difference_action]: the residual
    current in the chart approximation of 4.1.30,
    p. 388, has the literal difference density.
    No representation or normality premise is used. *)
Theorem current_rectifiable_source_difference_action (xi eta:X->V) (T S:C):
  Source xi T->Source eta S->Source (fun x=>xi x-eta x) (T-S).
Proof.
move=>hT hS phi.
have hI:=real_total_integral_subtract hH (hT phi) (hS phi).
have hEq:(fun x=>pairing (xi x-eta x) (ev phi x))=
    (fun x=>pairing (xi x) (ev phi x)-pairing (eta x) (ev phi x)).
  apply:funext=>x;by rewrite /pairing linearB.
have hDifference:action (T-S) phi=action T phi-action S phi.
  change (current_point_evaluation phi (T-S)=
    current_point_evaluation phi T-current_point_evaluation phi S).
  exact:linearB.
rewrite hEq hDifference;exact:hI.
Qed.

(** Source for [current_rectifiable_source_finite_sum_action]: the finite
    chart prefixes in 4.1.30, p. 388,
    have the exact finite sum of the
    original Hausdorff-density actions, by 2.4.4, p. 82. *)
Theorem current_rectifiable_source_finite_sum_action (I:finType)
    (xi:I->X->V) (T:I->C):
  (forall i,Source (xi i) (T i))->
  Source (fun x=>\sum_i xi i x) (\sum_i T i).
Proof.
move=>hT phi.
have hI:=@finite_signed_real_sum_integral R X I H hH (index_enum I)
  (fun i x=>pairing (xi i x) (ev phi x)) (fun i=>action (T i) phi)
  (fun i _=>hT i phi).
have hEq:(fun x=>pairing (\sum_i xi i x) (ev phi x))=
    (fun x=>\sum_i pairing (xi i x) (ev phi x)).
  apply:funext=>x;by rewrite /pairing linear_sum.
rewrite hEq current_value_finite_sum;exact:hI.
Qed.
End SourceArithmetic.
