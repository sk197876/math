(** Federer (1969), 4.3.16, p. 456. A compact preimage in the
    original domain admits one compact integral-flat representative
    with the same germ on that preimage. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentSupportGeometry IntegralCurrentClassesUP
  CurrentIntegralFlatCut CurrentIntegralFlatPatch.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [integral_flat_compact_germ]: the compact
    preimage argument for the proper-map assertion in Federer
    4.3.16, p. 456, using only the germs of 4.1.24, p. 381. *)
Theorem integral_flat_compact_germ
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU m)
    (K : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U) :
  @is_locally_integral_flat_current R h2 n U hU m T ->
  exists Q : @current_space R h2 n U hU m,
    @is_integral_flat_current R h2 n U hU m Q /\
    @current_support R h2 n U hU m (T-Q) `<=` ~` (smooth_compact_carrier K).
Proof.
exact: (@integral_flat_compact_germ_from_cuts R h2 n m U hU T K
  (@current_integral_flat_compact_cut R h2 n m U hU)).
Qed.
