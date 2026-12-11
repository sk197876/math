(** Federer (1969), 4.2.26, pp. 427 and 431. Vanishing
    modulo-nu mass detects the zero class in the deformation
    and isoperimetric arguments. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra
  FlatCurrentsUP FlatCurrentFinite IntegralCurrentClassesUP
  IntegralCurrentInclusions RectifiableCurrentWitnesses
  CompactLipschitzRetractEnlargement FlatChainsModNuCongruence
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuMassApprox
  FlatChainsModNuSliceLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationMassZero.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables nu m : nat.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation Mnu := (@nu_mass R h2 n U hU nu m).
Local Notation cong := (@nu_congruent R h2 n U hU nu m).
Local Notation empty := (@smooth_compact_empty R X NX hNX U).

(** Source for [nu_deformation_zero_mass]: the zero current
    has zero mass modulo nu by the original least-mass law
    in Federer 4.2.26, p. 426. *)
Lemma nu_deformation_zero_mass : Mnu 0 = 0%E.
Proof.
have hB := @nu_mass_le_rect_mass R h2 n U hU nu empty m 0
  (@rectifiable_current_zero R h2 n m U hU empty).
apply/eqP; rewrite eq_le nu_mass_ge0 andbT.
by rewrite current_mass_zero in hB.
Qed.

(** Source for [nu_deformation_mass_zero_congruent]: use
    F^nu_K(T) <= M^nu(T) from Federer 4.2.26, p. 427, on
    a compact neighbourhood of the support. *)
Lemma nu_deformation_mass_zero_congruent (T : C) :
  @is_integral_flat_current R h2 n U hU m T ->
  Mnu T = 0%E -> cong T 0.
Proof.
move=> hT h0; have [K hK] := hT.
have hF := integral_flat_current_is_flat_supported hK.
have [L [hInside _]] := @compact_lipschitz_retract_enlargement R n U hU K.
have hTIn x : @current_support R h2 n U hU m T x ->
    norm_domain_interior NX (smooth_compact_carrier L) x.
  move=> hx; apply: hInside.
  exact: (@flat_current_supported_support R h2 n m U hU K T hF x hx).
have hUpper := @federer_4_2_26_mass_flat_le R h2 n U hU nu L m
  T hT hTIn.
exists L; rewrite subr0.
apply/eqP; rewrite eq_le nu_flat_size_nonnegative andbT.
by rewrite h0 in hUpper.
Qed.

(** Source for [nu_deformation_congruent_refl]: the congruence
    of Federer 4.2.26, p. 424, is reflexive by the zero size. *)
Lemma nu_deformation_congruent_refl (T : C) : cong T T.
Proof. by exists empty; rewrite subrr nu_flat_size_zero. Qed.

(** Source for [nu_deformation_congruent_add]: the congruence
    of Federer 4.2.26, p. 424, respects addition, as used
    in the modular deformation decomposition on p. 431. *)
Lemma nu_deformation_congruent_add (T T' S S' : C) :
  cong T T' -> cong S S' -> cong (T + S) (T' + S').
Proof.
move=> hT hS.
have hOpp := @nu_congruent_sub R h2 n U hU nu m 0 0 S S'
  (nu_deformation_congruent_refl 0) hS.
rewrite !sub0r in hOpp.
have hSum := @nu_congruent_sub R h2 n U hU nu m T T' (-S) (-S') hT hOpp.
by rewrite !opprK in hSum.
Qed.
End NuDeformationMassZero.
