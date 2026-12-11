(** Federer (1969), 4.1.32, p. 393: the
    original measurable common-region piece is the
    same actual restriction as the compact-region
    abbreviation. Only the measurable evidence changes;
    the closed restricting set and original current
    remain identical.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  finfun classical_sets reals topology.
From Federer Require Import CurrentDensityUP
  Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion CurrentMeasurableRestriction
  CurrentMeasurableRestrictionWhole CompactCurrentSetRestriction
  PolyhedralFiniteArrangement PolyhedralArrangementCurrent.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [polyhedral_arrangement_compact_restriction]:
    the literal original arrangement piece has the
    same compact-region action, with arbitrary original
    representation and compactness evidence, supporting
    common multiplicities in 4.1.32, p. 393.
    No current representation is compared by unfolding
    its chosen measure or density. *)
Theorem polyhedral_arrangement_compact_restriction (R:realType)
    (h2:(1+1:R)!=0) n m q
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n))
      (fun _=>True))
    (a:'I_q->Hom (R_n R n) R^o) (c:'I_q->R) (sign:{ffun 'I_q->bool})
    (T:@full_current_space R h2 n m)
    (hT:@is_integration_representable_current R h2 n m (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) T)
    (hCompact:@compact (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))
      (@polyhedral_arrangement_region R n q (smooth_compact_carrier K) a c sign)):
  @polyhedral_arrangement_current_piece R h2 n m q K a c sign T hT=
    @current_compact_set_restriction R h2 n m (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x)
      (@polyhedral_arrangement_region R n q (smooth_compact_carrier K) a c sign)
      hCompact T hT.
Proof.
unfold polyhedral_arrangement_current_piece,current_compact_set_restriction.
apply:current_measurable_restriction_set_congruence;reflexivity.
Qed.
