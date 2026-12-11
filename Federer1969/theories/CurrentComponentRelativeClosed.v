(** Federer (1969), 4.1.31(2), pp. 389–390:
    once a component lies in the support,
    it is relatively closed in the domain
    obtained by deleting extraneous support.
    This uses the original relative support
    theorem and component maximality, with no
    measure-representation assumption. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms CurrentSpaces FunctionalSupportRelativeClosed
  ConnectedComponentRelativeClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentComponentRelativeClosed.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable B : set X.
Variable T : @current_space R h2 n U hU m.
Local Notation support := (@current_support R h2 n U hU m T).

(** Source for [current_supported_component_relative_closed]:
    the original component comparison in
    4.1.31(2), pp. 389–390, on
    the natural domain where the support
    has no part outside B. Relative
    closedness follows after the preceding
    positive local multiplicity gives C inside
    the support; it is not a premise
    added to the original component theorem. *)
Theorem current_supported_component_relative_closed a :
  B a -> @connected_component XT B a `<=` support ->
  @closed (subspace ((U `\` (support `\` B)) : set XT))
    (@connected_component XT B a).
Proof.
move=> hBa hCS.
pose C := @connected_component XT B a.
pose O := U `\` (support `\` B).
have [F [hF hSupport]] := @functional_support_relative_closed R X
  (A_m X R^o m) NX hNX U (@current_test_space R h2 n U hU m)
  (@current_test_value R h2 n U hU m) (@current_value R h2 n U hU m T).
have hSupportEquation : support = U `&` F := hSupport.
have hCF : C `<=` F.
  move=> x hCX.
  have hSX := hCS x hCX.
  have hIn : (U `&` F) x by rewrite -hSupportEquation.
  exact hIn.2.
have hClosureF : @closure XT C `<=` F.
  have h := @closureS XT C F hCF.
  by rewrite -((@closure_id XT F).1 hF) in h.
apply: (@closed_subspaceP XT O C).2.
exists (@closure XT C); first exact: closed_closure.
apply/seteqP; split=> x [hFirst hSecond].
- split; last exact hSecond.
  have hSX : support x.
    rewrite hSupportEquation.
    split; [exact hSecond.1 | exact: hClosureF x hFirst].
  have hBX : B x.
    apply: contrapT=> hNot; exact: hSecond.2 (conj hSX hNot).
  exact: (@connected_component_relative_closure XT B a hBa x (conj hBX hFirst)).
- split; last exact hSecond.
  exact: subset_closure hFirst.
Qed.
End CurrentComponentRelativeClosed.
