(** Federer (1969), 4.2.26, pp. 426 and 431. Fix the
    possible rectifiable and polyhedral lifts before
    choosing the common translation of the approximants. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  HilbertFormCompactness CurrentSpaces IntegralCurrentClassesUP
  RectifiableCurrentBasic RectifiableCurrentApproximationUP
  RectifiableCurrentWitnesses PolyhedralCurrentUnion FlatChainsModNuCongruence
  FlatChainsModNuPolyhedral NuDeformationStatement NuDeformationClasses.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitClassLifts.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variables nu p : nat.
Local Notation C := (@current_space R h2 n Full hFull p).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull p).
Local Notation Poly := (@is_integral_polyhedral_current R h2 n p Full hFull).
Local Notation Cong := (@nu_congruent R h2 n Full hFull nu p).
Local Notation rectMod := (@nu_deformation_in_class R h2 n nu p
  (@nu_rect_classes R h2 n Full hFull nu p)).
Local Notation polyMod := (@nu_deformation_in_class R h2 n nu p
  (@nu_polyhedral_classes R h2 n Full hFull nu p)).
Variable T : C.

(** Source for [nu_deformation_optional_rectifiable_lift]:
    select an ordinary rectifiable lift in case the
    class condition for (6) or (7) of Federer 4.2.26,
    p. 431 holds. The class definition is on p. 426. *)
Lemma nu_deformation_optional_rectifiable_lift :
  exists Y : C, Rect Y /\ (rectMod T -> Cong T Y).
Proof.
case: (pselect (rectMod T))=> hT.
  have [_ [Y [hY hEq]]] := (@nu_deformation_rect_class_lift R h2 n nu p T).1 hT.
  by exists Y.
exists 0; split; last by move=> /hT.
exists (smooth_compact_empty hNX Full).
exact: rectifiable_current_zero.
Qed.

(** Source for [nu_deformation_optional_polyhedral_lift]:
    select the ordinary integral polyhedral lift when
    the class condition for (8) or (9) of Federer 4.2.26,
    p. 431 is available. The class definition is on p. 426. *)
Lemma nu_deformation_optional_polyhedral_lift :
  exists Y : C, Poly Y /\ (polyMod T -> Cong T Y).
Proof.
case: (pselect (polyMod T))=> hT.
  have [_ [Y [hY hEq]]] := (@nu_deformation_poly_class_lift R h2 n nu p T).1 hT.
  by exists Y.
exists 0; split; last by move=> /hT.
exact: integral_polyhedral_union_zero.
Qed.
End NuDeformationUnitClassLifts.
