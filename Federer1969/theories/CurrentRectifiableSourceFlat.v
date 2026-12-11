(** Federer (1969), 4.1.30, p. 387:
    the original H^m wedge xi is an
    actual compactly supported flat current. Apply the
    preceding real-coefficient chart theorem before using
    any Lipschitz pushforward. Integer rectifiability and
    normality are not input assumptions. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentSpaces FlatCurrentsUP SmoothCompactSet
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentRectifiableSourceSealed CurrentRectifiableSimpleDensityFlat.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [current_rectifiable_source_flat]: actual flatness
    of the original source current in 4.1.30,
    p. 387. All real simple-tangent chart and
    mass-limit prerequisites have been derived before this
    application to the opaque current value. *)
Theorem current_rectifiable_source_flat (R:realType)
    (h2:(1+1:R)!=0) n m (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (hXi:@is_current_rectifiable_field R h2 n m U K xi):
  @is_flat_current R h2 n m U hU
    (@CurrentRectifiableSource.value R h2 n m U hU K xi hXi).
Proof.
exact:(@current_rectifiable_simple_density_flat R h2 n m U hU K xi
  (@CurrentRectifiableSource.value R h2 n m U hU K xi hXi) hXi
  (@CurrentRectifiableSource.laws R h2 n m U hU K xi hXi)).
Qed.
