(** Federer (1969), 4.1.31, p. 391:
    the first factor of the
    positive half-box has boundary -delta_0
    within (-1,1). Reuse the original
    ordered interval and its endpoint
    boundary from 4.1.8, p. 362;
    the endpoint 1 lies outside
    the containing open interval. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanOneCoordinate EuclideanLebesgueDimensions
  CurrentSpaces CurrentBoundary CurrentDirac CurrentOpenRestriction
  CurrentOpenRestrictionBoundary CurrentCompactInclusionRestriction
  OpenEuclideanCharacteristicCurrent EuclideanCharacteristicCurrent
  CurrentSegmentMapUP OrientedSegmentCurrentSealed OrientedSegmentCurrentBoundary
  ScalarSegmentCoordinateValues ScalarOrientedSegmentInterval
  MeasureUP GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section ScalarHalfInterval.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X := (R_n R 1%N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 1%N)).
Local Notation Full := (fun _ : X=>True).
Local Notation hFull := (fun (x : X) (_ : True)=>norm_full_domain_interior NX x).
Local Notation U := (@gauss_green_unit_cube R 1%N).
Local Notation hU := (@gauss_green_unit_cube_interior R 1%N).
Local Notation I := ([set z : X | 0<z ord0<1]).
Local Notation inc := (fun (x : X) (_ : U x)=>Logic.I).
Local Notation Q := (fun k=>@current_open_restriction R h2 1%N k U Full hU hFull inc).

(** Source for [gauss_green_positive_scalar_boundary]: the
    first oriented factor in the
    half-box boundary calculation has its
    negative endpoint at zero, 4.1.31,
    p. 391, by the actual
    segment boundary of 4.1.8, p. 362.
    The characteristic-set measurability evidence
    is arbitrary and carries no
    additional mathematical premise. *)
Theorem gauss_green_positive_scalar_boundary
    (hI : measure_measurable (@euclidean_lebesgue_measure R 1%N) I) :
  @current_boundary R h2 1%N 0%N U hU
    (@open_euclidean_characteristic_current R h2 1%N U hU I hI)=
    -@dirac_current R h2 1%N U hU 0.
Proof.
have hOriginal : hI=@scalar_segment_interval_measurable R 0 1.
  exact: Prop_irrelevance.
subst hI.
rewrite /open_euclidean_characteristic_current
  -(@scalar_oriented_segment_interval_current R h2 0 1 (@ltr01 R))
  -current_open_restriction_boundary oriented_segment_current_boundary.
rewrite (linB (hom_linear (Q 0%N))) !current_open_restriction_dirac.
have hOutside : ~U (@euclidean_one_embed R 1).
  move=> h; have hAt := h ord0.
  by rewrite /euclidean_one_embed ffunE normr1 ltxx in hAt.
have hZero : @euclidean_one_embed R 0=0.
  by apply/ffunP=> i; rewrite /euclidean_one_embed !ffunE.
by rewrite (@dirac_current_outside R h2 1%N U hU (@euclidean_one_embed R 1) hOutside) hZero sub0r.
Qed.
End ScalarHalfInterval.
