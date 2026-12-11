(** Federer (1969), 4.1.31, p.391:
    the original connected class-one
    boundary lies in the actual
    support of boundary(E_A). The
    preceding preparation gives a nonzero
    locally flat closed boundary current.
    The original positive component constancy
    theorem then includes the whole
    connected boundary in its support.
    No integral representation is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary CurrentSupportGeometry
  CurrentSupportExtensionality FlatCurrentsUP EuclideanSubmanifoldUP
  CompactSubmanifoldCurrentConstancy CurrentBoundedOpenBoundaryProperties
  EuclideanCharacteristicCurrent EuclideanDistributionMeasureContext
  CoveringFamilyUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GaussGreenBoundarySupport.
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
Local Notation T:=(@current_boundary R h2 n j.+1 Full hFull E).
Local Notation support:=(@current_support R h2 n Full hFull j.+1 T).

(** Source for [gauss_green_boundary_subset_current_support]:
    every original boundary point lies
    in the support of the
    actual boundary current in 4.1.31,
    p.391. Nonzeroness and the
    required local-flatness and support premises
    are derived from the original
    bounded nonempty open A and
    the original boundary hypotheses. *)
Theorem gauss_green_boundary_subset_current_support:B `<=` support.
Proof.
have [hLocal [hSupport [hClosed hNonzero]]]:=
  @bounded_open_characteristic_boundary_properties R h2 j A hA
    hOpen hBound hNonempty.
have [r [zeta [_ [_ [hEntire _]]]]] :=
  @connected_submanifold_supported_current_constancy R h2 n j Full hFull B
    (fun _ _ => Logic.I) hSubmanifold hConnected T hLocal hSupport hClosed hNonzero.
exact hEntire.
Qed.

(** Source for [gauss_green_boundary_current_support_exact]:
    exact support of the actual
    boundary current, 4.1.31, p.391,
    combining the original boundary-locality
    inclusion with the connected-component
    support inclusion. *)
Theorem gauss_green_boundary_current_support_exact:support=B.
Proof.
apply/seteqP;split;last exact:gauss_green_boundary_subset_current_support.
have [_ [hSupport _]]:=@bounded_open_characteristic_boundary_properties
  R h2 j A hA hOpen hBound hNonempty.
exact:hSupport.
Qed.
End GaussGreenBoundarySupport.
