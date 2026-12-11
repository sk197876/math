(** Federer (1969), 4.1.24, p. 382, and 4.2.26, pp. 427 and 431.
    Approximate a rectifiable lift in ordinary mass in the
    same compact factor as the primary modular approximants. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP InnerNorm HilbertFormCompactness
  SmoothCompactSet CurrentSpaces CurrentMassSealed CurrentSliceFlatLength
  IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentApproximationUP RectifiableCurrentFiniteSums
  RectifiableImageIntegral FlatChainsModNuSize FlatChainsModNuMass
  FlatChainsModNuMassApprox
  NuDeformationApproximationSupportSequence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationLiftApproximation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables nu m : nat.
Variable K : smooth_compact_set hNX U.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation Intg :=
  (@is_integral_current_supported_in R h2 n U hU m K).
Local Notation Rect :=
  (@is_rectifiable_current_supported_in R h2 n m U hU K).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation Fnu := (@nu_flat_size R h2 n U hU K nu m).
Local Notation q := (@nu_deformation_approximation_error R).

(** Source for [nu_deformation_rectifiable_lift_approximants]:
    the ordinary mass density on the fixed compact in
    Federer 4.1.24, p. 382, applied with the geometric
    errors of 4.2.26, p. 427, to the lift used on p. 431. *)
Lemma nu_deformation_rectifiable_lift_approximants (L : C) :
  Rect L -> exists Z : nat -> C,
    (forall i, Intg (Z i)) /\ (forall i, (M (Z i - L) < (q i)%:E)%E).
Proof.
move=> hL.
have hStep i := integral_current_mass_dense_in_rectifiable hL
  (@nu_deformation_approximation_error_positive R i).
have [Z hZ] := choice hStep.
exists Z; split; first by move=> i; exact: (hZ i).1.
move=> i; rewrite -[Z i - L]opprB current_mass_negate.
exact: (hZ i).2.
Qed.

(** Source for [nu_deformation_lift_paired_flat_sum]:
    the regular-cut argument of Federer 4.2.26, p. 427,
    applies to the two representatives used on p. 431.
    Ordinary mass errors on the lift control the modular
    flat errors in the same compact. *)
Lemma nu_deformation_lift_paired_flat_sum (T L : C) (Y Z : nat -> C) :
  Fnu (T - L) = 0%E -> Rect L -> (forall i, Intg (Z i)) ->
  (forall i, (Fnu (Y i - T) <= (q i)%:E)%E) ->
  (forall i, (M (Z i - L) <= (q i)%:E)%E) ->
  forall N, (\sum_(i < N) Fnu (Y i - Z i) <= 1%:E)%E.
Proof.
move=> hCong hL hZ hY hM N.
have hD i : Rect (Z i - L).
  exact: (rectifiable_current_subtract
    (integral_current_is_rectifiable_supported (hZ i)) hL).
have hF i : (Fnu (L - Z i) <= (q i)%:E)%E.
  rewrite -[L - Z i]opprB nu_flat_size_opp.
  exact: le_trans (nu_flat_size_le_rect_mass nu (hD i)) (hM i).
have hTerm i : (Fnu (Y i - Z i) <= (q i + q i)%:E)%E.
  have -> : Y i - Z i = (Y i - T) + ((T - L) + (L - Z i)).
    by rewrite !addrA !subrK.
  apply: le_trans (nu_flat_size_add_any _ _ _ _) _.
  have hB := @nu_flat_size_add_any R h2 n U hU nu K m (T - L) (L - Z i).
  rewrite hCong add0e in hB.
  rewrite EFinD; exact: leeD (hY i) (le_trans hB (hF i)).
apply: le_trans (_ : (\sum_(i < N) Fnu (Y i - Z i) <=
    \sum_(i < N) (q i + q i)%:E)%E) _.
  by apply: lee_sum => i _; exact: hTerm.
by rewrite sumEFin lee_fin; exact: nu_deformation_approximation_error_sum.
Qed.
End NuDeformationLiftApproximation.
