(** Federer (1969), 4.1.32, p. 393: a common
    closed-region restriction of a current already supported
    in K is its original finite-halfspace restriction.
    Prove equality on the original variation's conull
    support, retaining every closed boundary. No normality
    or finite total mass is used in this adapter.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  finfun classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentDomain CurrentSpaces CurrentSupportGeometry
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentRadonSupport
  CurrentRestrictionAlmostSets PolyhedralFiniteHalfspaces PolyhedralFiniteArrangement
  PolyhedralArrangementCurrent FiniteHalfspaceCurrentRestriction
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [polyhedral_arrangement_piece_finite_restriction]:
    the current is already carried by the original K,
    so adjoining K to an actual closed arrangement
    region changes no current value, supporting the finite
    cuts in 4.1.32, p. 393. The equality uses
    the original measurable restrictions, not new models. *)
Theorem polyhedral_arrangement_piece_finite_restriction (R:realType)
    (h2:(1+1:R)!=0) n m q
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n))
      (fun _=>True))
    (a:'I_q->Hom (R_n R n) R^o) (c:'I_q->R) (sign:{ffun 'I_q->bool})
    (T:@current_space R h2 n (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) m)
    (hT:@is_integration_representable_current R h2 n m (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) T):
  @current_support R h2 n (fun _=>True)
    (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x) m T `<=` smooth_compact_carrier K->
  @polyhedral_arrangement_current_piece R h2 n m q K a c sign T hT=
    @finite_halfspace_current_restriction R h2 n m q (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x)
      (@polyhedral_arrangement_covectors R n q a sign)
      (@polyhedral_arrangement_bounds R q c sign) T hT.
Proof.
move=>hSupport.
pose Full:=fun _:R_n R n=>True.
pose hFull:=fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
  (inner_norm (@euclidean_inner_productP R n)) x.
pose FT:=current_domain R n Full.
pose mu:=@NormalisedCurrent.measure R h2 n m Full hFull T hT.
pose hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).
pose b:=@polyhedral_arrangement_covectors R n q a sign.
pose d:=@polyhedral_arrangement_bounds R q c sign.
pose A:set FT:=[set x|@polyhedral_arrangement_region R n q
  (smooth_compact_carrier K) a c sign (set_val x)].
pose F:set FT:=[set x|@polyhedral_finite_halfspaces R n q b d (set_val x)].
pose hA:=@polyhedral_arrangement_current_measurable R h2 n m q K a c sign T hT.
pose hF:=@finite_halfspace_current_restriction_measurable R h2 n m q
  Full hFull b d T hT.
have hAgree:measure_almost_everywhere mu [set x:FT|A x<->F x].
  apply:(@measure_almost_everywhere_mono R FT mu hm _ _ _
    (@current_radon_outside_support_null R h2 n m Full hFull T hT))=>x hx.
  have hK:=hSupport (set_val x) hx.
  change (@polyhedral_arrangement_region R n q (smooth_compact_carrier K)
    a c sign (set_val x)<->F x).
  rewrite polyhedral_arrangement_region_halfspaces.
  split;first by move=>[_ hSides].
  by move=>hSides;split.
exact:(@current_measurable_restriction_almost_sets R h2 n m Full hFull
  T hT A F hA hF hAgree).
Qed.
