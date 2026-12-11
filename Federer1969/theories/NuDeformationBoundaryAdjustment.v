(** Federer (1969), 4.2.26, pp. 423 and 431. Adjust the integral
    approximant by a small integral filling so its boundary differs
    from the paired boundary approximant by a small integral error
    and an actual multiple of nu. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentMassSealed
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentAlgebra
  FlatChainsModNuSize TopologicalGroupUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationBoundaryAdjustment.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Variables nu j : nat.
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation integral d :=
  (@is_integral_current_supported_in R h2 n U hU d K).
Local Notation bd := (@current_boundary R h2 n j U hU).
Local Notation massBase d := (@CurrentMass.value R h2 n d U hU).
Local Notation flatMod := (@nu_flat_size R h2 n U hU K nu j).

(** Source for [nu_deformation_boundary_adjustment]: the integral
    terms permitted in Federer 4.2.26, p. 423, applied to the
    paired approximation on p. 429 to use the ordinary deformation
    in the modular deformation theorem, p. 431. *)
Lemma nu_deformation_boundary_adjustment (T : C j.+1) (B : C j) (e : R) :
  integral j.+1 T -> integral j B -> 0 < e ->
  exists (A Q : C j) (S : C j.+1),
    [ /\ integral j A, integral j Q, integral j.+1 S,
      integral j.+1 (T - S) & bd (T - S) = B + A + Q *+ nu /\
      (massBase j A + massBase j.+1 S <
        flatMod (bd T - B)%R + e%:E)%E ].
Proof.
move=> hT hB he.
have hG d := @integral_current_subgroup_supported R h2 n U hU K d.
have hBT : integral j (bd T - B).
  apply: (subgroup_mul (hG j) (integral_current_boundary_supported hT)).
  exact: (subgroup_inv (hG j) hB).
have hF := rectifiable_current_is_integral_flat_supported
  (integral_current_is_rectifiable_supported hBT).
have [A [S [Q [hA [hS [hQ [eD hM]]]]]]] :=
  @federer_4_2_26_integral_choice R h2 n U hU K nu j _ hF e he.
have [hIA hIS] := @federer_4_2_26_integral_terms R h2 n U hU K nu
  j (bd T - B) A Q S hBT hA hS hQ eD.
exists A, Q, S; split=> //.
  exact: (subgroup_mul (hG j.+1) hT (subgroup_inv (hG j.+1) hIS)).
split; last exact hM.
have eB := congr1 (fun C0 => C0 + B) eD.
rewrite /= subrK in eB.
rewrite linearB /= eB.
rewrite (addrAC A (bd S) (Q *+ nu)).
rewrite (addrAC (A + Q *+ nu) (bd S) B) addrK.
by rewrite -(addrA B A (Q *+ nu)) addrC.
Qed.
End NuDeformationBoundaryAdjustment.
