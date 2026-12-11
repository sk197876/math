(** Federer (1969), 4.1.32, p. 393: the
    original rectangular current on its full Cartesian
    source is the same actual current on full
    Euclidean space. Identify the earlier equal-domain
    transport of 4.1.11 with open restriction.
    This is equality bookkeeping only.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces CurrentEvaluation
  SmoothTestSpaces SmoothTestEvaluation CurrentDomainTransport CurrentOpenRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [current_equal_domain_restriction]: equal
    open presentations have the same actual restriction
    and equality-transport map, supporting the enclosing
    rectangle in Federer 4.1.32, p. 393. *)
Theorem current_equal_domain_restriction (R:realType) (h2:(1+1:R)!=0) n m
    (U V:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hV:forall x,V x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) V x)
    (e:U=V) (hVU:forall x,V x->U x)
    (T:@current_space R h2 n U hU m):
  @current_domain_transport R h2 n U hU V e hV m T=
    @current_open_restriction R h2 n m V U hV hU hVU T.
Proof.
subst V;have hProof:hV=hU:=Prop_irrelevance _ _;subst hV.
rewrite current_domain_transport_refl.
apply:(@current_values_extensional R h2 n m U hU)=>phi.
rewrite current_open_restriction_evaluation.
congr (@current_value R h2 n U hU m T _).
apply:(smooth_test_values_extensional (@current_smooth_space_laws R h2 n U hU m))=>x hx.
exact (esym (@current_open_test_extension_values R h2 n m U U hU hU hVU phi x)).
Qed.
