(** Federer (1969), 4.2.26, p. 431. In the actual deformation
    decomposition, rectifiability of the homotopy classes implies
    the integral-class conclusions (6)^nu and (7)^nu. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness CurrentSpaces CurrentBoundary CurrentBoundarySquared
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions PolyhedralCurrentUnion
  TopologicalGroupUP FlatChainsModNuCongruence FlatChainsModNuNormalMass
  FlatChainsModNuSliceLimit NuDeformationStatement NuDeformationClasses
  NuDeformationClassesAlgebra NuDeformationMassZero.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitClasses.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation IF d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation Poly d := (@is_integral_polyhedral_current R h2 n d Full hFull).
Local Notation Cong d := (@nu_congruent R h2 n Full hFull nu d).
Local Notation Bd d := (@current_boundary R h2 n d Full hFull).
Local Notation subClass d := (@nu_deformation_in_class R h2 n nu d).
Local Notation rectClasses d := (@nu_rect_classes R h2 n Full hFull nu d).
Local Notation rectMod d := (subClass d (rectClasses d)).
Local Notation integralMod d :=
  (subClass d (@nu_integral_classes R h2 n Full hFull nu d)).
Local Notation refl d :=
  (@nu_deformation_congruent_refl R h2 n Full hFull nu d).
Local Notation CongSub d A A' B B' hA hB :=
  (@nu_congruent_sub R h2 n Full hFull nu d A A' B B' hA hB).
Local Notation ClassPositive j :=
  (@nu_deformation_integral_class_positive R h2 n nu j).
Local Notation rectGroup d :=
  (@nu_deformation_rect_classes_subgroup R h2 n nu d).

(** Source for [rect_class_congruent]: Federer 4.2.26, p. 431,
    the rectifiable class is preserved by congruence. *)
Local Lemma rect_class_congruent d (U V : C d) :
  rectMod d U -> IF d V -> Cong d U V -> rectMod d V.
Proof.
move=> hU hV hCong.
exact: ((@nu_deformation_in_class_congruent R h2 n nu d (rectClasses d)
  U V (nu_deformation_in_class_flat hU) hV hCong).1 hU).
Qed.

(** Source for [integral_polyhedral_class]: Federer 4.2.26, p. 431,
    an integral polyhedral current gives a modular class. *)
Local Lemma integral_polyhedral_class d (P : C d) :
  Poly d P -> integralMod d P.
Proof.
move=> hP; apply: nu_deformation_integral_class_of_integral.
exact: integral_polyhedral_current_is_integral hP.
Qed.

(** Source for [nu_deformation_positive_unit_integral_classes]:
    the two integral-class implications in Federer 4.2.26,
    p. 431. The boundary of Q is congruent to dT minus dP,
    by taking the boundary of the deformation decomposition.
    The boundary of S is congruent to T minus (P + Q), so
    both classes satisfy the definition on p. 426. *)
Theorem nu_deformation_positive_unit_integral_classes j
    (T P Q : C j.+1) (S : C j.+2) :
  Poly j.+1 P -> Cong j.+1 T (P + Q + Bd j.+1 S) ->
  (rectMod j (Bd j T) -> rectMod j.+1 Q) ->
  (rectMod j.+1 T -> rectMod j.+2 S) ->
  (integralMod j.+1 T -> integralMod j.+1 Q /\ integralMod j.+2 S) /\
  (rectMod j (Bd j T) -> integralMod j.+1 Q).
Proof.
move=> hP hDec hRQ hRS.
have [hRP hRBP] := (ClassPositive j P).1 (integral_polyhedral_class hP).
have hQ : rectMod j (Bd j T) -> integralMod j.+1 Q.
  move=> hRBT; have hRectQ := hRQ hRBT.
  have hBD := nu_congruent_boundary hDec.
  rewrite !raddfD /= current_boundary_squared addr0 in hBD.
  have hC := CongSub j _ _ _ _ hBD (refl j (Bd j P)).
  rewrite [Bd j P + Bd j Q]addrC addrK in hC.
  have hDiff := nu_deformation_in_class_sub (rectGroup j) hRBT hRBP.
  have hF := nu_global_boundary_integral_flat
    (nu_deformation_in_class_flat hRectQ).
  apply/(ClassPositive j Q); split; first exact hRectQ.
  exact: (rect_class_congruent hDiff hF hC).
split; last exact hQ.
move=> hI.
have [hRT hRBT] := (ClassPositive j T).1 hI.
have hIQ := hQ hRBT.
split; first exact hIQ.
have hRectS := hRS hRT.
apply/(ClassPositive j.+1 S); split; first exact hRectS.
have hPQ := subgroup_mul
  (nu_deformation_in_class_subgroup (rectGroup j.+1))
  hRP (hRQ hRBT).
have hDiff := nu_deformation_in_class_sub (rectGroup j.+1) hRT hPQ.
have hC := CongSub j.+1 _ _ _ _ hDec (refl j.+1 (P + Q)).
rewrite [P + Q + Bd j.+1 S]addrC addrK in hC.
have hFS := nu_global_boundary_integral_flat
  (nu_deformation_in_class_flat hRectS).
exact: (rect_class_congruent hDiff hFS hC).
Qed.

(** Source for [nu_deformation_zero_unit_integral_class]:
    in degree zero the class I^nu is R^nu, Federer 4.2.26,
    p. 426. The degree-one S in (6)^nu on p. 431 has
    rectifiable boundary because dS is congruent to T minus P. *)
Theorem nu_deformation_zero_unit_integral_class
    (T P : C 0%N) (S : C 1%N) :
  Poly 0%N P -> Cong 0%N T (P + Bd 0%N S) ->
  (rectMod 0%N T -> rectMod 1%N S) ->
  integralMod 0%N T -> integralMod 1%N S.
Proof.
move=> hP hDec hRS hT.
have hRectP := nu_deformation_integral_class_rect
  (integral_polyhedral_class hP).
have hRectS := hRS hT.
apply/(ClassPositive 0%N S); split; first exact hRectS.
have hDiff := nu_deformation_in_class_sub (rectGroup 0%N) hT hRectP.
have hC := CongSub 0%N _ _ _ _ hDec (refl 0%N P).
rewrite [P + Bd 0%N S]addrC addrK in hC.
have hFS := nu_global_boundary_integral_flat
  (nu_deformation_in_class_flat hRectS).
exact: (rect_class_congruent hDiff hFS hC).
Qed.
End NuDeformationUnitClasses.
