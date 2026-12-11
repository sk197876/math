(** Federer (1969), 4.2.26, pp. 426 and 431. Additive subgroup
    laws in the actual quotient and the chain-class inclusions
    used in the deformation theorem modulo nu. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  CurrentBoundary CurrentBoundarySquared IntegralCurrentClassesUP
  IntegralCurrentGroupSpaces IntegralCurrentUnionInclusions
  IntegralCurrentUnionGroups PolyhedralCurrentUnion
  TopologicalGroupUP AdditiveSubgroupRepresentationUP
  FlatChainsModNuFactor FlatChainsModNuCongruence
  FlatChainsModNuPolyhedral NuDeformationStatement NuDeformationClasses.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationClassesAlgebra.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable nu : nat.
Local Notation CT d := (@current_space R h2 n Full hFull d).
Local Notation bd d := (@current_boundary R h2 n d Full hFull).
Local Notation GIF d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation Rect d := (@is_rectifiable_current R h2 n Full hFull d).
Local Notation Intg d := (@is_integral_current R h2 n Full hFull d).
Local Notation Poly d := (@is_integral_polyhedral_current R h2 n d Full hFull).
Local Notation Group d := (@nu_flat_chain_group R h2 n Full hFull nu d).
Local Notation ordinary d :=
  (@global_integral_flat_current_inclusion R h2 n d Full hFull).
Local Notation cls d := (@nu_flat_chain_class R h2 n Full hFull nu d).
Local Notation subClass d := (@nu_deformation_in_class R h2 n nu d).
Local Notation rectClasses d := (@nu_rect_classes R h2 n Full hFull nu d).
Local Notation polyClasses d := (@nu_polyhedral_classes R h2 n Full hFull nu d).
Local Notation intgClasses d := (@nu_integral_classes R h2 n Full hFull nu d).
Local Notation rectMod d := (subClass d (rectClasses d)).
Local Notation polyMod d := (subClass d (polyClasses d)).
Local Notation integralMod d := (subClass d (intgClasses d)).
Local Notation additive_subgroup V :=
  (@is_subgroup V (fun a b => a + b) (fun a => -a) 0).

(** Source for [nu_deformation_image_classes_subgroup]: the image
    of the ordinary additive subgroup is an additive subgroup
    in the actual quotient, as used for R^nu and P^nu in Federer
    4.2.26, p. 426. *)
Local Lemma nu_deformation_image_classes_subgroup m (P : set (CT m)) :
  additive_subgroup (CT m) P -> additive_subgroup (Group m)
    [set t | exists w, P (ordinary m w) /\ t = cls m w].
Proof.
move=> [h0 hAdd hOpp]; constructor.
- exists 0; split; first by rewrite raddf0.
  by rewrite /nu_flat_chain_class raddf0.
- move=> a b [x [hX ->]] [y [hY ->]].
  exists (x + y); split; first by rewrite raddfD; exact: hAdd.
  by rewrite /nu_flat_chain_class raddfD.
- move=> a [x [hX ->]].
  exists (- x); split; first by rewrite raddfN; exact: hOpp.
  by rewrite /nu_flat_chain_class raddfN.
Qed.

(** Source for [nu_deformation_rect_classes_subgroup]: the group
    R^nu of Federer 4.2.26, p. 426 is the image of the ordinary
    rectifiable current subgroup. *)
Lemma nu_deformation_rect_classes_subgroup m :
  additive_subgroup (Group m) (rectClasses m).
Proof.
apply: nu_deformation_image_classes_subgroup.
exact: (@rectifiable_current_union_subgroup R h2 n m Full hFull).
Qed.

(** Source for [nu_deformation_poly_classes_subgroup]: the group
    P^nu of Federer 4.2.26, p. 426 is the image of the ordinary
    integral polyhedral current subgroup. *)
Lemma nu_deformation_poly_classes_subgroup m :
  additive_subgroup (Group m) (polyClasses m).
Proof.
apply: nu_deformation_image_classes_subgroup.
exact: (@integral_polyhedral_union_subgroup R h2 n m Full hFull).
Qed.

(** Source for [nu_deformation_integral_classes_subgroup]: the
    group I^nu of Federer 4.2.26, p. 426 uses the intersection
    of the rectifiable subgroup with its boundary preimage. *)
Lemma nu_deformation_integral_classes_subgroup m :
  additive_subgroup (Group m) (intgClasses m).
Proof.
case: m => [|j]; first exact: nu_deformation_rect_classes_subgroup.
pose B := @nu_flat_chain_boundary R h2 n Full hFull nu j.
have hSub (x y : Group j.+1) : B (x - y) = B x - B y :=
  (@federer_4_2_26_chain_boundary R h2 n Full hFull nu j).2 x y.
have hB0 : B 0 = 0.
  have e := hSub 0 0.
  by rewrite !subrr in e.
have hBOpp x : B (- x) = - B x.
  have e := hSub 0 x.
  by rewrite hB0 !sub0r in e.
have hBAdd x y : B (x + y) = B x + B y.
  have e := hSub x (- y).
  by rewrite !opprK hBOpp opprK in e.
have [h0 hAdd hOpp] := @nu_deformation_rect_classes_subgroup j.+1.
have [hB0' hBAdd' hBOpp'] := @nu_deformation_rect_classes_subgroup j.
constructor.
- change (rectClasses j.+1 0 /\ rectClasses j (B 0)).
  by rewrite hB0; split.
- move=> x y [hx hxB] [hy hyB].
  change (rectClasses j.+1 (x + y) /\ rectClasses j (B (x + y))).
  by rewrite hBAdd; split; [exact: hAdd | exact: hBAdd'].
- move=> x [hx hxB].
  change (rectClasses j.+1 (- x) /\ rectClasses j (B (- x))).
  by rewrite hBOpp; split; [exact: hOpp | exact: hBOpp'].
Qed.

(** Source for [nu_deformation_in_class_subgroup]: actual
    representatives of a subgroup of the quotient in Federer
    4.2.26, pp. 424–426 form an additive subgroup of currents. *)
Lemma nu_deformation_in_class_subgroup m (P : set (Group m)) :
  additive_subgroup (Group m) P -> additive_subgroup (CT m) (subClass m P).
Proof.
move=> [h0 hAdd hOpp]; constructor.
- exists 0; by rewrite /nu_flat_chain_class !raddf0.
- move=> T S [x [<- hX]] [y [<- hY]].
  exists (x + y); by rewrite /nu_flat_chain_class !raddfD; split=> //;
     exact: hAdd.
- move=> T [x [<- hX]].
  exists (- x); by rewrite /nu_flat_chain_class !raddfN; split=> //;
     exact: hOpp.
Qed.

(** Source for [nu_deformation_in_class_sub]: subtracting two
    representatives of a subgroup preserves class membership,
    Federer 4.2.26, p. 426. *)
Lemma nu_deformation_in_class_sub m (P : set (Group m)) (T S : CT m) :
  additive_subgroup (Group m) P -> subClass m P T -> subClass m P S ->
  subClass m P (T - S).
Proof.
move=> hP hT hS.
have [_ hAdd hOpp] := @nu_deformation_in_class_subgroup m P hP.
exact: (hAdd T (- S) hT (hOpp S hS)).
Qed.

(** Source for [nu_deformation_rect_class_of_rectifiable]: the
    coset of an ordinary rectifiable current belongs to R^nu,
    Federer 4.2.26, p. 426. *)
Lemma nu_deformation_rect_class_of_rectifiable m (T : CT m) :
  Rect m T -> rectMod m T.
Proof.
move=> hT.
have hF := @rectifiable_current_is_integral_flat R h2 n m Full hFull T hT.
have hG := @global_integral_flat_current_group_laws R h2 n m Full hFull.
have [z ez] := additive_subgroup_representation_full hG hF.
exists z; split; first exact ez.
by exists z; rewrite ez.
Qed.

(** Source for [nu_deformation_poly_class_of_polyhedral]: the
    coset of an integral polyhedral current belongs to P^nu,
    Federer 4.2.26, p. 426. *)
Lemma nu_deformation_poly_class_of_polyhedral m (T : CT m) :
  Poly m T -> polyMod m T.
Proof.
exact: (@federer_4_2_26_polyhedral_classes R h2 n Full hFull nu m).1.
Qed.

(** Source for [nu_deformation_integral_class_of_integral]: the
    coset of an ordinary integral current belongs to I^nu,
    Federer 4.2.26, p. 426. *)
Lemma nu_deformation_integral_class_of_integral m (T : CT m) :
  Intg m T -> integralMod m T.
Proof.
case: m T => [|j] T; first exact: nu_deformation_rect_class_of_rectifiable.
move=> [K [hT hB]]; apply/nu_deformation_integral_class_positive; split;
  apply: nu_deformation_rect_class_of_rectifiable; by exists K.
Qed.

(** Source for [nu_deformation_poly_class_integral]: P^nu is
    contained in I^nu by the ordinary inclusion and the
    representative independence of the actual quotient,
    Federer 4.1.24, p. 381 and 4.2.26, p. 426. *)
Lemma nu_deformation_poly_class_integral m (T : CT m) :
  polyMod m T -> integralMod m T.
Proof.
move/nu_deformation_poly_class_lift=> [hF [P [hP hTP]]].
have hI := @integral_polyhedral_current_is_integral R h2 n m Full hFull P hP.
have hMod := @nu_deformation_integral_class_of_integral m P hI.
have hPF : GIF m P := nu_deformation_in_class_flat hMod.
exact: (@nu_deformation_in_class_congruent R h2 n nu m (intgClasses m) T P
  hF hPF hTP).2 hMod.
Qed.

(** Source for [nu_deformation_integral_class_rect]: I^nu is
    contained in R^nu by its definition, Federer 4.2.26, p. 426. *)
Lemma nu_deformation_integral_class_rect m (T : CT m) :
  integralMod m T -> rectMod m T.
Proof.
case: m T => [|j] T; first by [].
by move/nu_deformation_integral_class_positive=> [].
Qed.

(** Source for [nu_deformation_integral_class_boundary]: the
    boundary of I^nu satisfies the two defining rectifiable
    properties in Federer 4.2.26, p. 426, by boundary squared
    equal to zero, 4.1.7, p. 356. *)
Lemma nu_deformation_integral_class_boundary j (T : CT j.+1) :
  integralMod j.+1 T -> integralMod j (bd j T).
Proof.
case: j T => [|j] T; first by move/nu_deformation_integral_class_positive=> [].
move/nu_deformation_integral_class_positive=> [_ hB].
apply/nu_deformation_integral_class_positive; split; first exact hB.
rewrite current_boundary_squared.
have [h0 _ _] := @nu_deformation_in_class_subgroup j (rectClasses j)
  (@nu_deformation_rect_classes_subgroup j).
exact h0.
Qed.
End NuDeformationClassesAlgebra.
