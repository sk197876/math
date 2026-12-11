(** Federer (1969), 4.1.30, p. 387:
    seal the original Hausdorff-density current after
    deriving existence from the original summable field.
    The action law exposes no local-integrability witness. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentSpaces SmoothCompactSet CurrentRectifiableFieldUP
  CurrentRectifiableSourceUP CurrentRectifiableSourceExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Module Type CurrentRectifiableSourceSignature.
(** Source for [value]: the original H^m wedge xi in U,
    4.1.30, p. 387, with every summable-field input explicit. *)
Parameter value:forall (R:realType) (h2:(1+1:R)!=0) n m
  (U:set (R_n R n))
  (hU:forall x,U x->norm_domain_interior
    (inner_norm (@euclidean_inner_productP R n)) U x)
  (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
  (xi:R_n R n->exterior_power (R_n R n) m),
  @is_current_rectifiable_field R h2 n m U K xi->@current_space R h2 n U hU m.
(** Source for [laws]: its original test integral, 4.1.30, p. 387. *)
Parameter laws:forall (R:realType) (h2:(1+1:R)!=0) n m
  (U:set (R_n R n))
  (hU:forall x,U x->norm_domain_interior
    (inner_norm (@euclidean_inner_productP R n)) U x)
  (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
  (xi:R_n R n->exterior_power (R_n R n) m)
  (hXi:@is_current_rectifiable_field R h2 n m U K xi),
  @is_current_rectifiable_source R h2 n m U hU xi (@value R h2 n m U hU K xi hXi).
End CurrentRectifiableSourceSignature.

Module CurrentRectifiableSource:CurrentRectifiableSourceSignature.
(** Source for [value]: choose the proved original current,
    supporting 4.1.30, p. 387; hide the witness. *)
Definition value (R:realType) (h2:(1+1:R)!=0) n m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (hXi:@is_current_rectifiable_field R h2 n m U K xi):=
  projT1 (cid (@current_rectifiable_source_exists R h2 n m U hU K xi hXi)).
(** Source for [laws]: its original action law, 4.1.30, p. 387. *)
Lemma laws (R:realType) (h2:(1+1:R)!=0) n m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (hXi:@is_current_rectifiable_field R h2 n m U K xi):
  @is_current_rectifiable_source R h2 n m U hU xi (@value R h2 n m U hU K xi hXi).
Proof. exact:(projT2 (cid (@current_rectifiable_source_exists R h2 n m U hU K xi hXi))). Qed.
End CurrentRectifiableSource.
