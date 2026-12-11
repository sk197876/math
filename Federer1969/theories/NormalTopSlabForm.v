(** Federer (1969), 4.5.8, p. 481: the cutoffs beta_j o Y_{n+1} as
    smooth 0-forms on R^{n+1}.
    "Letting S_j = S restricted (beta_j o Y_{n+1}) ...": the interior
    product of 4.1.7, p. 355, is taken with a form of E^0(R^{n+1}).
    This file proves that beta_j o Y_{n+1} (NormalTopSlab.v), composed
    with the identification of scalars and 0-covectors, is the value of
    an element of E^0(R^{n+1}) = current_smooth_space with U = R^{n+1}. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormOpenDomainLaws ContinuousMultilinearUP NormClassHigherUP
  NormRegularity NormRegularityOperations NormRegularityLinearMaps
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness AlternatingForms CurrentCoefficientNorms
  SmoothFunctionSpaceUP CurrentSpaces CurrentZeroCovectorMaps
  NormalTopCutoff NormalTopSlab.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopSlabForm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNA := (@scalar_absolute_value_norm R).

(** Source for [normal_top_whole_interior]: every point of R^{n+1} is
    interior to R^{n+1}, so that E^m(R^{n+1}) and D_m(R^{n+1}) of
    Federer 4.1.7, p. 355, are defined with U = R^{n+1}, as in 4.5.8,
    p. 481.  Supporting lemma. *)
Lemma normal_top_whole_interior (x : X) : setT x ->
  norm_domain_interior NX setT x.
Proof. by move=> _; exact: norm_full_domain_interior. Qed.

Local Notation hU := normal_top_whole_interior.
Local Notation E0 := (@current_smooth_space R h2 (n + 1) setT hU 0).
Local Notation ev0 := (@current_smooth_value R h2 (n + 1) setT hU 0).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).

(** Source for [normal_top_slab_form_exists]: beta_j o Y_{n+1} belongs
    to E^0(R^{n+1}), the form used in S_j = S restricted (beta_j o
    Y_{n+1}), Federer 4.5.8, p. 481 (E^0 of 4.1.7, p. 355).  Supplied
    proof detail. *)
Lemma normal_top_slab_form_exists j :
  exists g : E0, forall x, ev0 g x = zf (normal_top_slab_cutoff j x).
Proof.
have hS := @current_smooth_space_laws R h2 (n + 1) setT hU 0.
have hc : norm_class_all_orders hNX
    (@current_form_comass_real_norm R h2 (n + 1) 0) setT
    (fun x => zf (normal_top_slab_cutoff j x)).
  move=> k; apply: (@norm_class_postcompose_linear R X R^o _ NX NA
    (@current_form_comass R h2 (n + 1) 0) hNX hNA
    (@current_form_comass_real_norm R h2 (n + 1) 0) setT
    (normal_top_slab_cutoff j) zf k).
    exact: (@current_scalar_zero_form_bounded R h2 (n + 1)).
  exact: (@normal_top_slab_cutoff_class R n j k).
have [g hg] := smooth_function_evaluation_surjective hS hc.
by exists g => x; exact: hg.
Qed.

End NormalTopSlabForm.
