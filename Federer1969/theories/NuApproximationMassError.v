(** Federer (1969), 4.2.20, p. 417, with modular
    normal mass as on p. 432. Bound the total error
    by the mass of the pushed first correction and
    the boundary of the second correction. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary CurrentBoundarySquared
  IntegralCurrentClassesUP FlatChainsModNuCongruence FlatChainsModNuMass
  FlatChainsModNuNormalMass FlatChainsModNuVariationNegate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuApproximationMassError.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation bd j := (@current_boundary R h2 n j Full hFull).
Local Notation IF m := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Cong m := (@nu_congruent R h2 n Full hFull nu m).
Local Notation Mnu m := (@nu_mass R h2 n Full hFull nu m).
Local Notation Nnu m := (@nu_normal_mass R h2 n Full hFull nu m).

(** Source for [nu_approximation_normal_mass_error]: the two
    corrections at the end of 4.2.20, p. 417, with the
    normal mass of p. 429 and modular classes on p. 432. *)
Lemma nu_approximation_normal_mass_error j (X0 Y : C j.+1) (S : C j.+2) :
  IF j.+1 Y -> IF j.+2 S -> Cong j.+1 X0 (-(Y + bd j.+1 S)) ->
  (Nnu j.+1 X0 <= Nnu j.+1 Y + Nnu j.+2 S)%E.
Proof.
move=> hY hS hC.
rewrite (federer_4_2_26_normal_mass_congruence hC) /nu_normal_mass.
have eB : bd j (-(Y + bd j.+1 S)) = -(bd j Y).
  rewrite linearN linearD.
  change (-(bd j Y + bd j (bd j.+1 S)) = -(bd j Y)).
  by rewrite (@current_boundary_squared R h2 n j Full hFull S) addr0.
rewrite eB !nu_mass_negate.
have hSum := @federer_4_2_26_mass_subadditive R h2 n Full hFull nu j.+1
  Y (bd j.+1 S) hY (nu_global_boundary_integral_flat hS).
apply: le_trans (leeD hSum (lexx _)) _.
have e : ((Mnu j.+1 Y + Mnu j (bd j Y)) +
    (Mnu j.+2 S + Mnu j.+1 (bd j.+1 S)))%E =
    (((Mnu j.+1 Y + Mnu j.+1 (bd j.+1 S)) + Mnu j (bd j Y)) + Mnu j.+2 S)%E.
  rewrite [Mnu j.+2 S + _]addeC addeA.
  by rewrite [Mnu j.+1 Y + Mnu j (bd j Y) + Mnu j.+1 (bd j.+1 S)]addeAC.
rewrite e.
exact: leeDl _ (nu_mass_ge0 _ _).
Qed.
End NuApproximationMassError.
