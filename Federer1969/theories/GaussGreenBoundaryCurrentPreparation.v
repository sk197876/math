(** Federer (1969), 4.1.31, p.391:
    the initial Gauss–Green constancy relation
    for the actual boundary of E^n
    restricted to the original bounded
    nonempty open set. Connected class-one
    boundary gives a positive scalar
    multiple of its actual oriented
    Hausdorff current. The coefficient is
    not yet identified with one. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentCoefficientNorms CurrentSpaces CurrentBoundary
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  CompactSubmanifoldCurrentConstancy EuclideanNormBoundedClosureCompact
  CurrentBoundedOpenBoundaryProperties EuclideanCharacteristicCurrent
  EuclideanDistributionMeasureContext CoveringFamilyUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GaussGreenBoundaryPreparation.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable j:nat.
Local Notation n:=j.+2.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>norm_full_domain_interior NX x).
Variable A:set X.
Hypothesis hOpen:@open XT A.
Hypothesis hBound:@metric_set_bounded R XT A.
Hypothesis hNonempty:exists x,A x.
Local Notation B:=(@closure XT A `\` A).
Hypothesis hConnected:@connected XT B.
Hypothesis hSubmanifold:@is_euclidean_submanifold R n j.+1 1 B.
Local Notation hA:=(@euclidean_distribution_measure_open R n A hOpen).
Local Notation E:=(@euclidean_characteristic_current R h2 n A hA).

(** Source for [gauss_green_boundary_current_preparation]:
    the first exact current relation in
    the original Gauss–Green proof, 4.1.31,
    p.391. All compactness, flatness,
    nonzeroness and Hausdorff finiteness needed
    for the orientation current are derived
    from the original hypotheses. Ambient
    dimension j+2 keeps boundary degree
    positive; the separate n=1 topology
    endpoint has already been isolated. *)
Theorem gauss_green_boundary_current_preparation:
  exists r:R,
  exists zeta:set_type (B:set XT)->
    real_norm_metric_space (@current_vector_mass_real_norm R h2 n j.+1),
  exists P:@current_space R h2 n Full hFull j.+1,
    0<r /\ @is_submanifold_orienting_field R h2 n j.+1 B zeta /\
    @is_submanifold_orientation_current R h2 n j.+1 Full hFull B zeta P /\
    @current_boundary R h2 n j.+1 Full hFull E=r*:P.
Proof.
have hCompact:=@bounded_open_norm_boundary_compact R n A hOpen hBound.
have [hLocal [hSupport [hClosed hNonzero]]]:=
  @bounded_open_characteristic_boundary_properties R h2 j A hA
    hOpen hBound hNonempty.
exact:(@compact_submanifold_supported_current_constancy R h2 n j Full hFull
  B (fun _ _=>Logic.I) hSubmanifold hCompact hConnected
  (@current_boundary R h2 n j.+1 Full hFull E)
  hLocal hSupport hClosed hNonzero).
Qed.
End GaussGreenBoundaryPreparation.
