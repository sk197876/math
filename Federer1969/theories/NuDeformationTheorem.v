(** Federer (1969), 4.2.26, p. 431. The deformation
    and isoperimetric inequalities for the original
    flat chains modulo nu. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  IntegralCurrentClassesUP IntegralCurrentGroupSpaces
  DeformationTheoremStatement
  FlatChainsModNuCongruence FlatChainsModNuPolyhedral FlatChainsModNuNormalMass
  ExtendedPositivePower NuDeformationStatement NuDeformationRescale
  NuDeformationTrivial NuDeformationUnitCompleted NuDeformationIsoperimetric
  NuDeformationIsoperimetricQuotient.

Import Order.TTheory GRing.Theory Num.Theory.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation Group d := (@nu_flat_chain_group R h2 n Full hFull nu d).
Local Notation GG d := (@global_integral_flat_current_group R h2 n d Full
  hFull).
Local Notation cls d := (@nu_flat_chain_class R h2 n Full hFull nu d).
Local Notation bd d := (@nu_flat_chain_boundary R h2 n Full hFull nu d).
Local Notation Mnu d := (@nu_chain_mass R h2 n Full hFull nu d).
Local Notation integral d := (@nu_integral_classes R h2 n Full hFull nu d).
Local Notation gamma d := (@deformation_theorem_constant R n d).

(** Source for [federer_4_2_26_deformation]: (4.2.9)^nu
    in Federer 4.2.26, p. 431, for the original quotient
    classes, their masses and their modular supports. *)
Theorem federer_4_2_26_deformation m :
  @nu_deformation_theorem_statement R h2 n nu m.
Proof.
apply: (@nu_deformation_theorem_from_unit_scale R h2 n nu m).
move=> hNu; case: m => [|j] T hT hN.
- case: (posnP n)=> [hn|hn].
    subst n; exists T, 0.
    exact: (@nu_deformation_zero_ambient R h2 nu 1 T hT ltr01).
  exact: (@nu_deformation_zero_unit R h2 n nu hNu T hn hT hN).
case: (leqP j.+1 n)=> [hjn|hnj].
  exact: (@nu_deformation_positive_unit R h2 n nu hNu j T hjn hT hN).
exists 0, 0, 0.
exact: (@nu_deformation_above_dimension R h2 n nu j 1 T hnj).
Qed.

(** Source for [federer_4_2_26_isoperimetric]: (4.2.10)^nu
    in Federer 4.2.26, p. 431. The integral filling
    represents the prescribed modular boundary. *)
Theorem federer_4_2_26_isoperimetric m :
  @nu_isoperimetric_theorem_statement R h2 n nu m.
Proof.
exact: (@federer_4_2_26_isoperimetric_of_deformation R h2 n nu m
  (@federer_4_2_26_deformation m)).
Qed.

(** Source for [federer_4_2_26_isoperimetric_quotient]:
    (4.2.10)^nu in Federer 4.2.26, p. 431, stated on
    literal elements of the quotient group. *)
Theorem federer_4_2_26_isoperimetric_quotient j :
  (0 < nu)%N -> forall tau : Group j.+1,
    integral j.+1 tau -> bd j tau = cls j (0 : GG j) ->
    exists S : Group j.+2, integral j.+2 S /\ bd j.+1 S = tau /\
      (extended_positive_power (Mnu j.+2 S) (j.+1%:R / j.+2%:R) <=
        (gamma j.+1)%:E * Mnu j.+1 tau)%E.
Proof.
exact: (@federer_4_2_26_isoperimetric_quotient_of_deformation R h2 n nu j
  (@federer_4_2_26_deformation j.+1)).
Qed.
End NuDeformationTheorem.
