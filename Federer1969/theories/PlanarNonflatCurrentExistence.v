(** Federer (1969), 4.1.31, p. 390:
    existence of the original planar current
    from its independently stated literal action.
    The witness uses only the earlier
    actual segment, derivative and point currents. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorPowers CurrentSpaces CurrentDirectionalDerivative
  PointMultivectorCurrentSealed OrientedSegmentCurrentSealed
  PlanarNonflatGeometry PlanarNonflatCurrentUP PlanarNonflatCurrentAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [planar_nonflat_current_exists]: an
    actual continuous original current satisfies the
    printed derivative-integral and signed endpoint action.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_exists (R : realType) (h2 : (1+1:R)!=0) :
  exists T : @current_space R h2 2%N (fun _ => True)
    (@planar_nonflat_domain_open R) 1%N,
    @is_planar_nonflat_current R h2 T.
Proof.
eexists; exact: (@planar_nonflat_derivative_candidate_laws R h2).
Qed.
