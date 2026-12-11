(** Federer (1969), 4.1.32, p. 393: the original
    restriction of a compact represented current is compact.
    Its exact index is the old support intersected with the
    closed side. This adapter proves the compactness needed for
    the original point join.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentIntegrationCriterion CurrentSupportGeometry SmoothCompactSet
  HalfspaceCurrentRestriction HalfspaceCurrentRestrictionSupport
  PolyhedralHalfspaceGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [halfspace_current_restriction_compact]: compactness
    of the exact closed-halfspace cut used in the cone argument
    of Federer 4.1.32, p. 393. The current need only be represented
    and compactly supported; no finite total mass is added. *)
Theorem halfspace_current_restriction_compact (R:realType)
    (h2:(1+1:R)!=0) n m (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (a:Hom (R_n R n) R^o) (c:R)
    (T:@current_space R h2 n U hU m)
    (hT:@is_integration_representable_current R h2 n m U hU T)
    (hCompact:@compact (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))
      (@current_support R h2 n U hU m T)):
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (@current_support R h2 n U hU m
      (@halfspace_current_restriction R h2 n m U hU a c T hT)).
Proof.
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose K:=@Build_smooth_compact_set R (R_n R n)
  (inner_norm (@euclidean_inner_productP R n)) hNX U
  (@current_support R h2 n U hU m T)
  (fun x hx=>hx.1) hCompact.
pose L:=@polyhedral_halfspace_compact_index R n U K a c.
apply:(@current_support_compact_bound R h2 n m U hU L
  (@halfspace_current_restriction R h2 n m U hU a c T hT)).
apply:(@halfspace_restriction_support_index R h2 n m U hU a c T hT K).
by move=>x hx.
Qed.
