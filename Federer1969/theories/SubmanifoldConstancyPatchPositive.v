(** Federer (1969), 4.1.31(2), p. 390:
    a local comparison at a point of
    the current support has positive
    nonnegative multiplicity. Otherwise every
    original test in its neighbourhood
    would have zero current action. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentSupportGeometry CurrentSupportAgreement
  SubmanifoldConstancyPatchUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_constancy_patch_positive]: the
    choice of a positive r from
    C intersect spt Gamma nonempty,
    4.1.31(2), p. 390. This
    consequence uses the independent local
    comparison law and actual support. *)
Theorem submanifold_constancy_patch_positive
    (R : realType) (h2 : (1+1 : R) != 0) n j
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (T : @current_space R h2 n U hU j.+1)
    (b : R_n R n) (Q : set (R_n R n)) (p : R)
    (eta : set_type (Q : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n j.+1)) :
  @is_submanifold_constancy_patch R h2 n j U hU B T b Q p eta ->
  @current_support R h2 n U hU j.+1 T b -> 0 < p.
Proof.
move=> hPatch hSupport.
have hNonnegative := submanifold_constancy_patch_nonnegative hPatch.
case: (lerP p 0)=> hSign; last by [].
have hZero : p = 0 by apply/eqP; rewrite eq_le hSign hNonnegative.
have [W [hW [hWb [hWU [hBQ [P [hP hAgree]]]]]]] :=
  submanifold_constancy_patch_test_germ hPatch.
have hZeroAgree (phi : @current_test_space R h2 n U hU j.+1)
    (hPhi : @current_test_support R h2 n j.+1 U hU phi `<=` W) :
    @current_value R h2 n U hU j.+1 T phi =
      @current_value R h2 n U hU j.+1 0 phi.
  rewrite linear0 hom_zeroE (hAgree phi hPhi) hZero mul0r.
  reflexivity.
have hOutside := @current_support_difference_agreement R h2 n j.+1 U hU
  T 0 W hW hZeroAgree.
rewrite subr0 in hOutside.
exact: False_ind _ ((hOutside b hSupport).2 hWb).
Qed.
