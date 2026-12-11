(** Federer (1969), 4.1.32, p. 393: the
    halfspace restriction is linear on the original
    represented currents and independent of all
    representation witnesses. The same smooth scalar
    tests approximate every current, so preceding
    scalar limit uniqueness proves the laws without
    comparing private density choices.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentEvaluation CurrentPointEvaluation CurrentIntegrationCriterion
  CurrentRepresentableLinear HalfspaceCurrentRestriction HalfspaceRestrictionTestLimit
  RealFiniteOrderLimitSum ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum
  RealScalarOrderLimits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section HalfspaceCurrentRestrictionAlgebra.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Variable U:set (R_n R n).
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Variable a:Hom (R_n R n) R^o.
Variable c:R.
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation Represented:=(@is_integration_representable_current R h2 n m U hU).
Local Notation Restrict:=(fun (T:C) (hT:Represented T)=>
  @halfspace_current_restriction R h2 n m U hU a c T hT).
Local Notation Test:=(fun k=>@halfspace_multiplier_test R h2 n m U hU a c k).
Local Notation hMeasurable:=(fun (T:C) (hT:Represented T)=>
  @halfspace_current_restriction_measurable R h2 n m U hU a c T hT).

(** Source for [halfspace_restriction_proof_independent]:
    every representation witness gives the same original
    halfspace restriction, supporting 4.1.32, p. 393.
    Equality follows on all actual tests. *)
Theorem halfspace_restriction_proof_independent (T:C) (hT hT':Represented T):
  Restrict T hT=Restrict T hT'.
Proof.
apply:(@current_values_extensional R h2 n m U hU)=>phi.
have hFirst:=@halfspace_restriction_test_limit R h2 n m U hU a c T hT
  (hMeasurable T hT) phi.
have hSecond:=@halfspace_restriction_test_limit R h2 n m U hU a c T hT'
  (hMeasurable T hT') phi.
exact:EFin_inj (extended_order_limit_unique hFirst hSecond).
Qed.

(** Source for [halfspace_restriction_congruence]: equal
    original currents have equal halfspace restrictions,
    used for the simplex cut proof of 4.1.32,
    p. 393. Arbitrary representation witnesses remain. *)
Theorem halfspace_restriction_congruence (T S:C)
    (hT:Represented T) (hS:Represented S):T=S->Restrict T hT=Restrict S hS.
Proof. move=>hEqual;subst S;exact:halfspace_restriction_proof_independent. Qed.

(** Source for [halfspace_restriction_linear]: the
    original halfspace restriction preserves each real
    linear combination, extending the simplex cut
    argument to both polyhedral classes in 4.1.32,
    p. 393. No normalization premise is imposed. *)
Theorem halfspace_restriction_linear b (T S:C)
    (hT:Represented T) (hS:Represented S)
    (hSum:Represented (b*:T+S)):
  Restrict (b*:T+S) hSum=b*:Restrict T hT+Restrict S hS.
Proof.
apply:(@current_values_extensional R h2 n m U hU)=>phi.
have hTLimit:=@halfspace_restriction_test_limit R h2 n m U hU a c T hT
  (hMeasurable T hT) phi.
have hSLimit:=@halfspace_restriction_test_limit R h2 n m U hU a c S hS
  (hMeasurable S hS) phi.
have hSumLimit:=@halfspace_restriction_test_limit R h2 n m U hU a c
  (b*:T+S) hSum (hMeasurable (b*:T+S) hSum) phi.
have hLinearLimit:=@real_finite_order_limit_linear R
  (fun k=>@current_value R h2 n U hU m T (Test k phi))
  (fun k=>@current_value R h2 n U hU m S (Test k phi))
  (@current_value R h2 n U hU m (Restrict T hT) phi)
  (@current_value R h2 n U hU m (Restrict S hS) phi) b hTLimit hSLimit.
have hPoint k:@current_value R h2 n U hU m (b*:T+S) (Test k phi)=
    b*(@current_value R h2 n U hU m T (Test k phi))+
      @current_value R h2 n U hU m S (Test k phi).
  exact:(linearP (@current_point_evaluation R h2 n m U hU (Test k phi)) b T S).
have hSequence:(fun k=>(@current_value R h2 n U hU m (b*:T+S) (Test k phi))%:E)=
    (fun k=>(b*(@current_value R h2 n U hU m T (Test k phi))+
      @current_value R h2 n U hU m S (Test k phi))%:E).
  apply:funext=>k;by rewrite hPoint.
rewrite hSequence in hSumLimit.
have hEqual:=EFin_inj (extended_order_limit_unique hSumLimit hLinearLimit).
rewrite hEqual.
exact:esym (linearP (@current_point_evaluation R h2 n m U hU phi)
  b (Restrict T hT) (Restrict S hS)).
Qed.

(** Source for [halfspace_restriction_zero]: the
    original zero current restricts to zero,
    including the empty halfspace and empty source
    cases of 4.1.32, p. 393. *)
Theorem halfspace_restriction_zero (hZero:Represented (0:C)):
  Restrict 0 hZero=0.
Proof.
apply:(@current_values_extensional R h2 n m U hU)=>phi.
have hLimit:=@halfspace_restriction_test_limit R h2 n m U hU a c 0 hZero
  (hMeasurable 0 hZero) phi.
have hSource:(fun k=>(@current_value R h2 n U hU m (0:C) (Test k phi))%:E)=
    (fun _=>(0:R)%:E).
  apply:funext=>k;by rewrite linear0 hom_zeroE.
rewrite hSource in hLimit.
have hValue:=EFin_inj (extended_order_limit_unique hLimit (@real_constant_order_limit R 0)).
by rewrite hValue linear0 hom_zeroE.
Qed.
End HalfspaceCurrentRestrictionAlgebra.
