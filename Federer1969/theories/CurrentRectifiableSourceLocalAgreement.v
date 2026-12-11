(** Federer (1969), 4.1.31, pp. 389, 391:
    localize the original Hausdorff-density
    action before applying 4.1.30.
    Two actual source currents agree
    on tests whose support lies
    where their coefficient fields agree. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing
  CurrentSpaces CurrentEvaluation CurrentSupportGeometry CurrentTestOutside
  SmoothFunctionSupport
  CurrentRectifiableSourceUP HausdorffMeasure MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_source_local_agreement]:
    supporting compact localization of the
    original orientation current in 4.1.31,
    p. 391. Only equality on
    the original test support is
    needed; no mass, normality or
    global field equality is added. *)
Theorem current_rectifiable_source_local_agreement
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U W : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (a b : R_n R n -> exterior_power (R_n R n) m)
    (T S : @current_space R h2 n U hU m) :
  @is_current_rectifiable_source R h2 n m U hU a T ->
  @is_current_rectifiable_source R h2 n m U hU b S ->
  (forall x,W x->a x=b x) ->
  forall phi : @current_test_space R h2 n U hU m,
    @current_test_support R h2 n m U hU phi `<=` W ->
    @current_value R h2 n U hU m T phi=@current_value R h2 n U hU m S phi.
Proof.
move=> hT hS hFields phi hSupport.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose DT := @current_test_space R h2 n U hU m.
have hPair : (fun x => pairing (a x) (@current_test_value R h2 n U hU m phi x))=
    (fun x => pairing (b x) (@current_test_value R h2 n U hU m phi x)).
  apply: funext=> x.
  case: (pselect (W x))=> hW; first by rewrite (hFields x hW).
  have hValue : @current_test_value R h2 n U hU m phi x=0.
    case: (pselect (U x))=> hUx.
    - apply: contrapT=> hNonzero.
      have hAt := @smooth_function_nonzero_in_support R X (A_m X R^o m) NX hNX U
        DT (@current_test_value R h2 n U hU m) phi x hUx hNonzero.
      exact: hW (@hSupport x hAt).
    - exact:(@current_test_value_outside R h2 n m U hU phi x hUx).
  by rewrite hValue !(bil0r (@pairing_bilinear R X R^o m)).
have hFirst := hT phi; rewrite hPair in hFirst.
exact: EFin_inj (measure_integral_unique hFirst (hS phi)).
Qed.
