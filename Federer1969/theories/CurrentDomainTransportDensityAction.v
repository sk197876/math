(** Federer (1969), 4.1.31, p. 391:
    equal presentations of the original
    open cube preserve its literal
    integral current action. This is
    equality transport of existing public
    spaces, with no new representation
    or measure premise. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading CurrentSpaces
  CurrentOpenDensityActionUP CurrentDomainTransport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [current_domain_transport_density_action]: the
    original Hausdorff face integral has
    the same actual test action
    under the equal Cartesian/cube domain
    presentations, supporting 4.1.31, p. 391. *)
Theorem current_domain_transport_density_action
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U V : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hV : forall x,V x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) V x)
    (e : U=V) (mu : set (R_n R n)->\bar R)
    (xi : R_n R n->exterior_power (R_n R n) m)
    (T : @current_space R h2 n U hU m) :
  @is_open_current_density_action R h2 n m U hU mu xi T ->
  @is_open_current_density_action R h2 n m V hV mu xi
    (@current_domain_transport R h2 n U hU V e hV m T).
Proof.
subst V.
have hProof : hV=hU := Prop_irrelevance _ _; subst hV.
by rewrite current_domain_transport_refl.
Qed.
