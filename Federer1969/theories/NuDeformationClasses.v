(** Federer (1969), 4.2.26, pp. 424, 426 and 429. Lifts and
    mass bounds for the actual global quotient classes used in
    the deformation theorem modulo nu on pp. 431–432. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  CurrentBoundary IntegralCurrentClassesUP IntegralCurrentGroupSpaces
  IntegralCurrentUnionInclusions PolyhedralCurrentUnion RectifiableCurrentBasic
  AdditiveSubgroupRepresentationUP FlatChainsModNuCongruence
  FlatChainsModNuRepresentative FlatChainsModNuPolyhedral FlatChainsModNuMass
  FlatChainsModNuMassApprox FlatChainsModNuNormalMass NuDeformationStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationClasses.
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
Local Notation Mnu d := (@nu_mass R h2 n Full hFull nu d).
Local Notation Nnu d := (@nu_normal_mass R h2 n Full hFull nu d).
Local Notation bd d := (@current_boundary R h2 n d Full hFull).
Local Notation GIF d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation Rect d := (@is_rectifiable_current R h2 n Full hFull d).
Local Notation Poly d := (@is_integral_polyhedral_current R h2 n d Full hFull).
Local Notation Cong d := (@nu_congruent R h2 n Full hFull nu d).
Local Notation Group d := (@nu_flat_chain_group R h2 n Full hFull nu d).
Local Notation GG d :=
  (@global_integral_flat_current_group R h2 n d Full hFull).
Local Notation ordinary d :=
  (@global_integral_flat_current_inclusion R h2 n d Full hFull).
Local Notation hGG d :=
  (@global_integral_flat_current_group_laws R h2 n d Full hFull).
Local Notation cls d := (@nu_flat_chain_class R h2 n Full hFull nu d).
Local Notation subClass d := (@nu_deformation_in_class R h2 n nu d).
Local Notation rectMod d :=
  (subClass d (@nu_rect_classes R h2 n Full hFull nu d)).
Local Notation polyMod d :=
  (subClass d (@nu_polyhedral_classes R h2 n Full hFull nu d)).
Local Notation integralMod d :=
  (subClass d (@nu_integral_classes R h2 n Full hFull nu d)).

(** Source for [nu_deformation_in_classE]: membership of an
    actual representative is the predicate of its coset in
    the quotient, Federer 4.2.26, pp. 424 and 426. *)
Lemma nu_deformation_in_classE m (P : set (Group m)) (z : GG m) :
  subClass m P (ordinary m z) <-> P (cls m z).
Proof.
split; last by move=> hz; exists z.
move=> [w [ew hw]].
have e : w = z := additive_subgroup_representation_injective (hGG m) ew.
by rewrite -e.
Qed.

(** Source for [nu_deformation_in_class_flat]: the classes in
    Federer 4.2.26, pp. 424–426 are classes of integral flat currents. *)
Lemma nu_deformation_in_class_flat m (P : set (Group m)) (T : CT m) :
  subClass m P T -> GIF m T.
Proof.
move=> [z [<- _]].
exact: additive_subgroup_representation_member (hGG m) z.
Qed.

(** Source for [nu_deformation_in_class_congruent]: a predicate
    of the coset is independent of the integral flat representative,
    Federer 4.2.26, pp. 424–426. *)
Lemma nu_deformation_in_class_congruent m (P : set (Group m)) (T S : CT m) :
  GIF m T -> GIF m S -> Cong m T S ->
  (subClass m P T <-> subClass m P S).
Proof.
move=> hT hS hC.
have [z ez] := additive_subgroup_representation_full (hGG m) hT.
have [w ew] := additive_subgroup_representation_full (hGG m) hS.
have c : cls m z = cls m w.
  apply: (@federer_4_2_26_chain_class_eq R h2 n Full hFull nu m z w).2.
  by rewrite ez ew.
by rewrite -ez -ew !nu_deformation_in_classE c.
Qed.

(** Source for [nu_deformation_image_class_lift]: the preimage
    on actual currents of the image of a class of integral flat
    chains is its saturation by congruence, as used for R^nu
    and P^nu in Federer 4.2.26, p. 426. *)
Local Lemma nu_deformation_image_class_lift m (P : set (CT m)) (T : CT m) :
  P `<=` GIF m ->
  subClass m [set t | exists w, P (ordinary m w) /\ t = cls m w] T <->
    GIF m T /\ exists Q, P Q /\ Cong m T Q.
Proof.
move=> hP; split.
- move=> [z [<- [w [hW eW]]]]; split.
  + exact: additive_subgroup_representation_member (hGG m) z.
  exists (ordinary m w); split; first exact hW.
  exact: (@federer_4_2_26_chain_class_eq R h2 n Full hFull nu m z w).1 eW.
move=> [hT [Q [hQ hC]]].
have [z ez] := additive_subgroup_representation_full (hGG m) hT.
have [w ew] := additive_subgroup_representation_full (hGG m) (hP Q hQ).
exists z; split; first exact ez.
exists w; split; first by rewrite ew.
apply: (@federer_4_2_26_chain_class_eq R h2 n Full hFull nu m z w).2.
by rewrite ez ew.
Qed.

(** Source for [nu_deformation_rect_class_lift]: the rectifiable
    classes in Federer 4.2.26, p. 426 have genuine rectifiable lifts. *)
Lemma nu_deformation_rect_class_lift m (T : CT m) :
  rectMod m T <-> GIF m T /\ exists Q, Rect m Q /\ Cong m T Q.
Proof.
apply: nu_deformation_image_class_lift.
exact: (@rectifiable_current_is_integral_flat R h2 n m Full hFull).
Qed.

(** Source for [nu_deformation_poly_class_lift]: the polyhedral
    classes in Federer 4.2.26, p. 426 have genuine integral
    polyhedral lifts, as used on p. 431. *)
Lemma nu_deformation_poly_class_lift m (T : CT m) :
  polyMod m T <-> GIF m T /\ exists P, Poly m P /\ Cong m T P.
Proof.
apply: nu_deformation_image_class_lift => P hP.
apply: (@rectifiable_current_is_integral_flat R h2 n m Full hFull).
apply: (@integral_current_is_rectifiable R h2 n m Full hFull).
exact: (@integral_polyhedral_current_is_integral R h2 n m Full hFull P hP).
Qed.

(** Source for [nu_deformation_integral_class_positive]: the
    positive-degree class on p. 426 of Federer 4.2.26 requires
    rectifiable classes for the current and its actual boundary. *)
Lemma nu_deformation_integral_class_positive j (T : CT j.+1) :
  integralMod j.+1 T <-> rectMod j.+1 T /\ rectMod j (bd j T).
Proof.
split.
- move=> [z [<- [hz hb]]]; split; first by exists z.
  have e := (@federer_4_2_26_chain_boundary R h2 n Full hFull nu j).1 z.
  rewrite e in hb.
  exists (@nu_chain_boundary_carrier R h2 n Full hFull j z).
  by rewrite nu_chain_boundary_carrierE.
move=> [[z [<- hz]] hB].
rewrite -nu_chain_boundary_carrierE nu_deformation_in_classE in hB.
exists z; split; first reflexivity.
split; first exact hz.
by rewrite (@federer_4_2_26_chain_boundary R h2 n Full hFull nu j).1.
Qed.

(** Source for [nu_deformation_integral_class_lifts]: the same
    positive-degree membership on p. 426 gives two ordinary
    rectifiable lifts, one for each of the two modular classes. *)
Lemma nu_deformation_integral_class_lifts j (T : CT j.+1) :
  integralMod j.+1 T <->
  GIF j.+1 T /\ exists (A : CT j.+1) (B : CT j),
    [ /\ Rect j.+1 A, Rect j B, Cong j.+1 T A & Cong j (bd j T) B ].
Proof.
rewrite nu_deformation_integral_class_positive !nu_deformation_rect_class_lift.
split.
- move=> [[hT [A [hA hTA]]] [_ [B [hB hTB]]]].
  by split; [exact hT | exists A, B].
move=> [hT [A [B [hA hB hTA hTB]]]]; split.
- by split; [exact hT | exists A].
split; first exact: nu_global_boundary_integral_flat hT.
by exists B.
Qed.

(** Source for [nu_deformation_rect_class_finite_mass]: by
    congruence invariance, the modular mass of an R^nu class
    is bounded by the ordinary mass of its rectifiable lift,
    Federer 4.2.26, pp. 426–427. *)
Lemma nu_deformation_rect_class_finite_mass m (T : CT m) :
  rectMod m T -> (Mnu m T < +oo)%E.
Proof.
move/nu_deformation_rect_class_lift=> [_ [Q [[K hQ] hC]]].
rewrite (federer_4_2_26_mass_congruence hC).
exact: le_lt_trans (nu_mass_le_rect_mass nu hQ)
  (rectifiable_current_finite_mass hQ).
Qed.

(** Source for [nu_deformation_integral_class_finite_normal_mass]:
    I^nu classes have finite N^nu in Federer 4.2.26, p. 429,
    since the rectifiable classes in both degrees have finite mass. *)
Lemma nu_deformation_integral_class_finite_normal_mass m (T : CT m) :
  integralMod m T -> (Nnu m T < +oo)%E.
Proof.
case: m T => [|j] T; first exact: nu_deformation_rect_class_finite_mass.
move/nu_deformation_integral_class_positive=> [hT hB].
apply: lte_add_pinfty; exact: nu_deformation_rect_class_finite_mass.
Qed.
End NuDeformationClasses.
