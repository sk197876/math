(** Federer (1969), 4.1.30, p. 387:
    the original Hausdorff-density current is supported
    in the original compact K. Prove this
    from its actual integral action and the
    existing compact-test support criterion of 4.1.7. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing
  PairingLinear CurrentSpaces CurrentSupportGeometry SmoothFunctionSupport
  SmoothTestSpaces CurrentCoefficientNorms SmoothCompactSet
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP
  SummableRealArithmetic LatticeL1ApproximationLaws HausdorffMeasure CurrentRectifiableFieldUP CurrentRectifiableSourceUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_source_support]: compact support
    of H^m wedge xi in the original
    K subset U, 4.1.30, p. 387.
    An arbitrary current satisfying the original
    action law has this support; no mass
    or normality premise is introduced. *)
Theorem current_rectifiable_source_support (R:realType) (h2:(1+1:R)!=0) n m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (T:@current_space R h2 n U hU m):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_current_rectifiable_source R h2 n m U hU xi T->
  @current_support R h2 n U hU m T `<=` smooth_compact_carrier K.
Proof.
move=>hXi hT.
apply:(@current_support_compact_criterion R h2 n m U hU K T).2=>phi hDisjoint.
have hPoint:forall x,pairing (xi x) (@current_test_value R h2 n U hU m phi x)=0.
  move=>x;case:(pselect (smooth_compact_carrier K x))=>hK.
  - have hValue:@current_test_value R h2 n U hU m phi x=0.
      apply:contrapT=>hNonzero.
      have hSupp:=@smooth_function_nonzero_in_support R (R_n R n)
        (A_m (R_n R n) R^o m)
        (inner_norm (@euclidean_inner_productP R n))
        (inner_norm_real_norm (@euclidean_inner_productP R n)) U
        (@current_test_space R h2 n U hU m)
        (@current_test_value R h2 n U hU m) phi x
        (smooth_compact_in_domain K x hK) hNonzero.
      exact:(hDisjoint x hSupp).2 hK.
    by rewrite hValue -pairing_rightE linear0.
  - by rewrite (current_rectifiable_field_outside hXi hK) -pairing_leftE linear0.
have hZero:(fun x=>pairing (xi x) (@current_test_value R h2 n U hU m phi x))=
    (fun _=>0:R).
  apply:funext=>x;exact:hPoint.
have hAction:=hT phi;rewrite hZero in hAction.
have hIntegral:=@real_total_zero_integral R (R_n R n)
  (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
  (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).
exact:(EFin_inj (measure_integral_unique hAction hIntegral)).
Qed.
