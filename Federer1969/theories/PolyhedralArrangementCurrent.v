(** Federer (1969), 4.1.32, p. 393: the
    actual closed-region restrictions in a common finite
    arrangement. A compact base K is retained exactly;
    it need not be convex. These operations abbreviate
    the existing original measurable restriction and do
    not choose a triangulation or a new current model.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  finfun classical_sets reals constructive_ereal topology.
From Federer Require Import IsotropyGroupTopology
  Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMeasurableRestriction
  PolyhedralFiniteArrangement DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP TopologicalBorel
  MeasureUP RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralArrangementCurrent.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m q:nat.
Local Notation X:=(R_n R n).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X
  (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation FT:=(current_domain R n Full).
Variable K:smooth_compact_set hNX Full.
Variable a:'I_q->Hom X R^o.
Variable c:'I_q->R.
Variable sign:{ffun 'I_q->bool}.
Variable T:@current_space R h2 n Full hFull m.
Variable hT:@is_integration_representable_current R h2 n m Full hFull T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation A:=[set x:FT|@polyhedral_arrangement_region R n q
  (smooth_compact_carrier K) a c sign (set_val x)].

(** Source for [polyhedral_arrangement_current_measurable]:
    each original closed arrangement region is measurable
    for the actual ||T||, supporting the final finite
    refinement of 4.1.32, p. 393. This uses only
    actual compact K and the original Radon variation. *)
Theorem polyhedral_arrangement_current_measurable:measure_measurable mu A.
Proof.
pose hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m Full hFull T hT).
pose hm:=distribution_representation_measure hBase.
pose hr:=distribution_representation_radon hBase.
have hClosed:@closed FT A.
  apply:preimage_closed;last first.
  - apply:polyhedral_arrangement_region_closed.
    exact:compact_closed (@metric_hausdorff R (real_norm_metric_space hNX))
      (smooth_compact_is_compact K).
  - move=>x hx;exact:(@set_type_val_continuous (real_norm_metric_space hNX) Full x).
exact:(@borel_regular_borel_measurable R FT mu hm
  (radon_borel_regular hm hr) A (closed_borel_set hClosed)).
Qed.

(** Source for [polyhedral_arrangement_current_piece]: the
    literal original T restricted to one closed common
    region, supporting 4.1.32, p. 393. The actual
    restricting set includes all its boundary points. *)
Definition polyhedral_arrangement_current_piece:@current_space R h2 n Full hFull m:=
  @current_measurable_restriction R h2 n m Full hFull T hT A
    polyhedral_arrangement_current_measurable.
End PolyhedralArrangementCurrent.
