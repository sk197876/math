(** Federer (1969), 4.2.26, pp. 424, 426 and 431.
    The actual representatives and any witnesses of
    congruence can be included in the compact used for
    the deformation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentMassSealed IntegralCurrentClassesUP
  IntegralCurrentMonotone RectifiableCurrentApproximationUP
  FlatChainsModNuCongruence FlatChainsModNuSize.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitLiftIndex.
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
Local Notation CT := (@current_space R h2 n Full hFull p).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Cong := (@nu_congruent R h2 n Full hFull nu p).
Local Notation Fnu J := (@nu_flat_size R h2 n Full hFull J nu p).
Variable T U : CT.
Variable P : Prop.
Hypothesis hG : P -> Cong T U.

(** Source for [nu_deformation_optional_congruence_index]:
    choose a compact witnessing the congruence in the
    sense of Federer 4.2.26, p. 424, when the stated
    class condition on p. 431 holds. *)
Lemma nu_deformation_optional_congruence_index :
  exists J : Index, P -> Fnu J (T - U) = 0%E.
Proof.
case: (pselect P)=> hP.
  have [J hJ] := hG hP.
  by exists J.
exists (smooth_compact_empty hNX Full).
by move=> /hP.
Qed.

(** Source for [nu_deformation_zero_size_enlarge]:
    the original compact-index monotonicity on Federer
    pp. 423–425 moves a congruence witness to a common
    compact for the construction on p. 431. *)
Lemma nu_deformation_zero_size_enlarge (K J : Index) :
  car K `<=` car J -> Fnu K (T - U) = 0%E -> Fnu J (T - U) = 0%E.
Proof.
move=> hK h0.
apply/eqP; rewrite eq_le nu_flat_size_nonnegative andbT -h0.
exact: (@nu_flat_size_mono R h2 n Full hFull nu K J p _ hK).
Qed.
End NuDeformationUnitLiftIndex.
