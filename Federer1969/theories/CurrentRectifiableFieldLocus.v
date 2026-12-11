(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 387:
    the literal nonzero locus is measurable
    and lies in the original compact K.
    Derive both facts from the original field
    hypotheses rather than add source premises. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading CurrentCoefficientNorms SmoothCompactSet
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  CountablyMeasurableUP CountablyMeasurableFunctions MeasureUP
  HausdorffMeasure CurrentRectifiableFieldUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RectifiableFieldLocus.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X := (R_n R n).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation V := (exterior_power X m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation H := (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).
Variable U:set X.
Variable K:smooth_compact_set hNX U.
Variable xi:X->V.
Hypothesis hXi:@is_current_rectifiable_field R h2 n m U K xi.

(** Source for [current_rectifiable_locus_in_compact]: W is contained
    in K in the setting of 4.1.30,
    p. 387. The empty locus is allowed. *)
Theorem current_rectifiable_locus_in_compact:
  current_rectifiable_field_locus xi `<=` smooth_compact_carrier K.
Proof.
move=>x hx;apply:contrapT=>hOutside.
have hZero:=current_rectifiable_field_outside hXi hOutside.
change (is_true (xi x != 0)) in hx.
by move: hx; rewrite hZero eqxx.
Qed.

(** Source for [current_rectifiable_locus_measurable]: measurability of
    W={xi<>0}, needed to apply 3.2.18 in
    4.1.30, p. 388. It follows from
    the original H^m measurability of xi. *)
Theorem current_rectifiable_locus_measurable:
  measure_measurable H (current_rectifiable_field_locus xi).
Proof.
pose f:=partial_function_total (fun x=>(xi x:real_norm_metric_space hVN)).
have hClosed:@closed (real_norm_metric_space hVN) [set (0:real_norm_metric_space hVN)].
  apply:accessible_closed_set1;apply:hausdorff_accessible;exact:metric_hausdorff.
have hMeas:=@measurable_function_nonzero_locus R X
  (real_norm_metric_space hVN) H
  (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
  0 f hClosed (current_rectifiable_field_measurable hXi).
have hSet:partial_function_nonzero_locus 0 f=current_rectifiable_field_locus xi.
  apply/seteqP;split=>x.
  - move=>[v [hV hNonzero]].
    change (xi x=v) in hV; change (is_true (xi x != 0)); rewrite hV.
    apply/eqP;exact:hNonzero.
  - move=>hNonzero;exists (xi x);split;first reflexivity.
    change (is_true (xi x != 0)) in hNonzero.
    move=>hZero; by rewrite hZero eqxx in hNonzero.
by rewrite -hSet.
Qed.
End RectifiableFieldLocus.
