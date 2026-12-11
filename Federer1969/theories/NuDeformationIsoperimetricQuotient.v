(** Federer (1969), 4.2.26, p. 431. Write the positive-degree
    isoperimetric inequality on the actual quotient classes.
    The boundary and mass are the original induced operations. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary
  IntegralCurrentGroupSpaces FlatChainsModNuCongruence FlatChainsModNuNormalMass
  ExtendedPositivePower DeformationTheoremStatement NuDeformationStatement
  NuDeformationIsoperimetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuIsoperimetricQuotient.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation CC d := (@nu_flat_chain_group R h2 n Full hFull nu d).
Local Notation GG d :=
  (@global_integral_flat_current_group R h2 n d Full hFull).
Local Notation inc d :=
  (@global_integral_flat_current_inclusion R h2 n d Full hFull).
Local Notation cls d := (@nu_flat_chain_class R h2 n Full hFull nu d).
Local Notation bd d := (@nu_flat_chain_boundary R h2 n Full hFull nu d).
Local Notation cBd d := (@nu_chain_boundary_carrier R h2 n Full hFull d).
Local Notation Mt d := (@nu_chain_mass R h2 n Full hFull nu d).
Local Notation integral d := (@nu_integral_classes R h2 n Full hFull nu d).
Local Notation gamma d := (@deformation_theorem_constant R n d).

(** Source for [federer_4_2_26_isoperimetric_quotient_of_deformation]:
    Federer 4.2.26, p. 431, (4.2.10)^nu in positive degree m = j + 1.
    The deformation premise is in the same degree. Every object in
    the conclusion lives on the literal congruence class. *)
Theorem federer_4_2_26_isoperimetric_quotient_of_deformation j :
  @nu_deformation_theorem_statement R h2 n nu j.+1 ->
  (0 < nu)%N -> forall tau : CC j.+1,
    integral j.+1 tau -> bd j tau = cls j (0 : GG j) ->
    exists S : CC j.+2, integral j.+2 S /\ bd j.+1 S = tau /\
      (extended_positive_power (Mt j.+2 S) (j.+1%:R / j.+2%:R) <=
        (gamma j.+1)%:E * Mt j.+1 tau)%E.
Proof.
move=> hDef hNu tau hI hB.
have [z [_ eTau]] := hI.1.
subst tau.
have hIZ : @nu_deformation_in_class R h2 n nu j.+1 (integral j.+1)
    (inc j.+1 z) by exists z.
rewrite (@federer_4_2_26_chain_boundary R h2 n Full hFull nu j).1 in hB.
have hC := (@federer_4_2_26_chain_class_eq R h2 n Full hFull nu j
  (cBd j z) (0 : GG j)).1 hB.
rewrite nu_chain_boundary_carrierE raddf0 in hC.
have [S [hSI [hSB hSM]]] := @federer_4_2_26_isoperimetric_of_deformation
  R h2 n nu j.+1 hDef hNu (inc j.+1 z) hIZ hC.
have [s [eS HS]] := hSI.
exists (cls j.+2 s); split; first exact: HS.
rewrite -eS in hSB hSM.
split.
  rewrite (@federer_4_2_26_chain_boundary R h2 n Full hFull nu j.+1).1.
  apply: (@federer_4_2_26_chain_class_eq R h2 n Full hFull nu j.+1
    (cBd j.+1 s) z).2.
  by rewrite nu_chain_boundary_carrierE.
rewrite (@federer_4_2_26_chain_masses R h2 n Full hFull nu j.+2 s).1
  (@federer_4_2_26_chain_masses R h2 n Full hFull nu j.+1 z).1.
exact: hSM.
Qed.
End NuIsoperimetricQuotient.
