(** Federer (1969), 4.1.32, p. 393: the original
    closed affine halfspace is Borel on every original current
    domain. This supplies the relative Borel input to the old
    4.1.7 pushforward-restriction theorem without any boundary-null
    assumption.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals topology.
From Federer Require Import IsotropyGroupTopology
  Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain PolyhedralHalfspaceGeometry TopologicalBorel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [halfspace_domain_borel]: the restricting set in
    the fourth proposition of Federer 4.1.32, p. 393, is relative
    Borel even when the original domain is an arbitrary subset. *)
Theorem halfspace_domain_borel (R:realType) n (U:set (R_n R n))
    (a:Hom (R_n R n) R^o) (c:R):
  borel_set [set x:current_domain R n U | (a (set_val x) <= c)%R].
Proof.
apply:closed_borel_set.
pose XT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)).
exact (@preimage_closed (current_domain R n U) XT
  (fun x : current_domain R n U=>set_val x) (@polyhedral_closed_halfspace R n a c)
  (fun x _=>@set_type_val_continuous XT U x) (@polyhedral_halfspace_closed R n a c)).
Qed.
