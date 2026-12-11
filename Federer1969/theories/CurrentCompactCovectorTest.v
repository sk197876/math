(** Federer (1969), 4.1.7, p. 358,
    used in 4.1.30, p. 388:
    a compact scalar plateau turns a
    constant covector into an actual test
    with that covector value on any
    prescribed compact set. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms AlternatingZero CurrentSpaces CurrentConstantFields
  SmoothCompactSet CurrentScalarCutoffs CurrentScalarCutoffFormTest.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [current_compact_covector_test_exists]: compact
    localization of the constant coordinate covectors
    used for the target density of
    4.1.30, p. 388. The prescribed
    compact set may be empty and
    either degree may be zero. *)
Theorem current_compact_covector_test_exists
    (R:realType) (h2:(1+1:R)!=0) n m
    (U:R_n R n->Prop)
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (a:A_m (R_n R n) R^o m):
  exists phi:@current_test_space R h2 n U hU m,
    forall x,smooth_compact_carrier K x->@current_test_value R h2 n U hU m phi x=a.
Proof.
have[gamma [W [_ [hKW [_ hGamma]]]]]:=@current_compact_scalar_cutoff R h2 n U hU K.
exists (@current_scalar_cutoff_form_test R h2 n m U hU
  (@current_constant_form R h2 n U hU m a) gamma).
move=>x hKX.
rewrite (@current_scalar_cutoff_form_test_values R h2 n m U hU _ gamma x
  (smooth_compact_in_domain K x hKX)).
rewrite (@hGamma x (@hKW x hKX)) zero_formK.
by rewrite (@current_constant_form_values R h2 n U hU m a x
  (smooth_compact_in_domain K x hKX)) scale1r.
Qed.
