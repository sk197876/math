(** Federer (1969), 4.1.31, p.390:
    the literal planar example is not
    locally flat. Compact local flatness
    would give flatness; the original section
    law would then recover the current
    from its zero first-coordinate image. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormRegularity InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanBlockLinearMaps LipschitzUP CurrentSpaces FlatCurrentsUP
  FlatCurrentUnion CurrentCompactMapProper CurrentCompactPushforwardAlgebra
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatSmoothPushforward CurrentFlatPushforwardZero CurrentFlatLipschitzSection
  CurrentCompactLocallyFlat PlanarNonflatGeometry PlanarNonflatCoordinates
  PlanarNonflatCurrentUP PlanarNonflatCurrentSupport PlanarNonflatSectionMaps
  PlanarNonflatCurrentProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section PlanarNonflatCurrentNotFlat.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation Full := (fun d => fun _ : R_n R d => True).
Local Notation hFull := (fun d (x : R_n R d) (_ : True) => norm_full_domain_interior
  (inner_norm (@euclidean_inner_productP R d)) x).
Local Notation Include := (@euclidean_first_injection_map R 1%N 1%N).
Local Notation Project := (@euclidean_first_block_map R 1%N 1%N).
Local Notation hFImage := (fun (x : R_n R 1%N) (_ : True) => Logic.I).
Local Notation hGImage := (fun (x : R_n R 2%N) (_ : True) => Logic.I).
Local Notation hFLocal := (@planar_nonflat_inclusion_locally_lipschitz R).
Local Notation hGLocal := (@planar_nonflat_projection_locally_lipschitz R).
Local Notation F := (@CurrentFlatLipschitzPushforward.value R h2 1%N 2%N 1%N
  (Full 1%N) (Full 2%N) (hFull 1%N) (hFull 2%N) Include hFImage hFLocal).
Local Notation G := (@CurrentFlatLipschitzPushforward.value R h2 2%N 1%N 1%N
  (Full 2%N) (Full 1%N) (hFull 2%N) (hFull 1%N) Project hGImage hGLocal).

(** Source for [planar_nonflat_current_not_flat]: the
    independently specified original planar current
    does not belong to the actual
    compact-index union of flat currents.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_not_flat
    (T : @current_space R h2 2%N (Full 2%N) (hFull 2%N) 1%N)
    (hT : @is_planar_nonflat_current R h2 T) :
  ~@is_flat_current R h2 2%N 1%N (Full 2%N) (hFull 2%N) T.
Proof.
move=> hFlat.
pose hCompact := @planar_nonflat_current_compact R h2 T hT.
pose hSmooth := @planar_nonflat_projection_smooth R.
pose hProper := @current_compact_map_proper R h2 2%N 1%N 1%N
  (Full 2%N) (Full 1%N) (hFull 2%N) T Project hGImage
  (norm_class_continuous (hSmooth 0%N)) hCompact.
have hSmoothImage := @current_flat_lipschitz_pushforward_smooth R h2 2%N 1%N 1%N
  (Full 2%N) (Full 1%N) (hFull 2%N) (hFull 1%N) Project hGImage hGLocal
  T hFlat hSmooth hProper.
have hProjected : G T hFlat=0.
  apply: (eq_trans hSmoothImage).
  exact: (@planar_nonflat_current_projection_zero R h2 T hT hCompact).
have hSupport : @current_support R h2 2%N (Full 2%N) (hFull 2%N) 1%N T `<=`
    Include @` Full 1%N.
  rewrite -planar_nonflat_axis_image.
  move=> x hx; exact: (@planar_nonflat_current_support_upper R h2 T hT x hx).2.
have hFixed := @current_flat_lipschitz_section_supported_fixed R h2 1%N 2%N 1%N
  (Full 1%N) (Full 2%N) (hFull 1%N) (hFull 2%N) Include Project
  hFImage hGImage hFLocal hGLocal
  (fun x _=>@euclidean_first_block_injectionK R 1%N 1%N x) T hFlat hSupport.
pose hGFlat := proj1 (@CurrentFlatLipschitzPushforward.laws R h2 2%N 1%N 1%N
  (Full 2%N) (Full 1%N) (hFull 2%N) (hFull 1%N) Project hGImage hGLocal T hFlat).
pose hZero := @flat_current_zero R h2 1%N 1%N (Full 1%N) (hFull 1%N).
have hCongruence := @current_flat_lipschitz_pushforward_congruence R h2 1%N 2%N 1%N
  (Full 1%N) (Full 2%N) (hFull 1%N) (hFull 2%N) Include hFImage hFLocal
  (G T hFlat) 0 hGFlat hZero hProjected.
have hZeroImage := @current_flat_lipschitz_pushforward_zero R h2 1%N 2%N 1%N
  (Full 1%N) (Full 2%N) (hFull 1%N) (hFull 2%N) Include hFImage hFLocal hZero.
apply: (@planar_nonflat_current_nonzero R h2 T hT).
exact: (eq_trans hFixed (eq_trans hCongruence hZeroImage)).
Qed.

(** Source for [planar_nonflat_current_not_locally_flat]:
    local flatness would become global flatness
    on the already proved compact support,
    contradicting the preceding original section argument.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_not_locally_flat
    (T : @current_space R h2 2%N (Full 2%N) (hFull 2%N) 1%N)
    (hT : @is_planar_nonflat_current R h2 T) :
  ~@is_locally_flat_current R h2 2%N 1%N (Full 2%N) (hFull 2%N) T.
Proof.
move=> hLocal; apply: (@planar_nonflat_current_not_flat T hT).
exact: (@current_compact_locally_flat R h2 2%N 1%N (Full 2%N) (hFull 2%N) T
  (@planar_nonflat_current_compact R h2 T hT) hLocal).
Qed.
End PlanarNonflatCurrentNotFlat.
