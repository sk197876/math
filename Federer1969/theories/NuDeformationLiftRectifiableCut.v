(** Federer (1969), 4.1.7, p. 356, and 4.2.26, pp. 424 and 431.
    The actual strict superlevel cut preserves differences of
    finite-mass currents, including nonnormal rectifiable lifts. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness CurrentDomain CurrentSpaces CurrentMassSealed
  CurrentIntegrationCriterion CurrentMeasurableRestriction CurrentSlicesUP
  CurrentSliceFlatLength LipschitzUP LipschitzBasic
  MetricLocalLipschitzContinuity
  AdmissibleDeformationUP AdmissibleDeformationSuperlevel
  FlatChainsModNuSlice NuDeformationCutoffIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationLiftRectifiableCut.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Local Notation Rep :=
  (@is_integration_representable_current R h2 n m Full hFull).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation lip := hu.2.
Local Notation hc := (@admissible_weight_continuous R n u hu).
Local Notation lc := (metric_local_lipschitz_continuous_whole
  (metric_lipschitz_is_local lip)).
Local Notation cut T hT r :=
  (@nu_deformation_superlevel_cut R h2 n u hu m T hT r).
Local Notation lo T hT r :=
  (@current_measurable_restriction R h2 n m Full hFull T hT
    (@current_slice_closed_sublevel R n Full u r)
    (@current_slice_closed_sublevel_measurable R h2 n Full hFull
      u lc m T hT r)).

(** Source for [cut_as_difference]: Federer 4.2.26, p. 431,
    the cut is the difference of two strict superlevel restrictions. *)
Local Lemma cut_as_difference (T : C) (hT : Rep T) r :
  cut T hT r = T - lo T hT r.
Proof.
have e := @nu_flat_sublevel_pair R h2 n Full hFull u lip m T hT r.
rewrite /nu_deformation_superlevel_cut (Prop_irrelevance hc lc).
by apply/eqP; rewrite eq_sym subr_eq addrC -e.
Qed.

(** Source for [nu_deformation_rectifiable_cut_subtract]:
    the restriction of a difference in Federer 4.2.26,
    p. 424. Apply the finite-mass result of 4.1.7 and 4.2.1
    to the positive cuts used in the deformation on p. 431. *)
Lemma nu_deformation_rectifiable_cut_subtract (T S : C)
    (hT : Rep T) (hS : Rep S) (hD : Rep (T - S)) r :
  (M T < +oo)%E -> (M S < +oo)%E -> (M (T - S) < +oo)%E ->
  cut (T - S) hD r = cut T hT r - cut S hS r.
Proof.
move=> hMT hMS hMD.
have e : T - S = (-1) *: S + T by rewrite scaleN1r addrC.
have hLin : Rep ((-1) *: S + T) by rewrite -e.
have hMLin : (M ((-1) *: S + T) < +oo)%E by rewrite -e.
have eLo := @nu_flat_sublevel_congr R h2 n Full hFull u lip m
  (T - S) ((-1) *: S + T) hD hLin r e.
have hLo := @nu_flat_sublevel_linear R h2 n Full hFull u lip m
  (-1) S T hS hT hLin r hMS hMT hMLin.
rewrite !cut_as_difference eLo hLo scaleN1r.
rewrite !opprD !opprK [lo S hS r - lo T hT r]addrC.
by rewrite addrACA.
Qed.
End NuDeformationLiftRectifiableCut.
