(** Federer (1969), 4.2.2, p. 397: the images f#P of currents P in
    R^n with spt P contained in {u > 0}, where f is u admissible.  Federer
    applies 4.1.14 to f restricted to a neighbourhood of spt P; here P
    is restricted to the open domain W = {u > 0} and pushed forward by
    the 4.1.14 flat Lipschitz pushforward from W.  The map
    [admissible_image] is total; it is zero when the restriction of P
    to W is not flat, a case never used.  We prove linearity, the
    support inclusion, normality, the boundary formula and the mass
    bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP NormOpenDomainLaws SmoothCompactSet
  CurrentDomain CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed NormalCurrentsUP FlatCurrentsUP
  FlatCurrentUnion CurrentOpenRestriction CurrentOpenRestrictionNormal
  CurrentOpenRestrictionSupport CurrentOpenRestrictionBoundary
  CurrentBoundarySupport CurrentFlatSupportNeighbourhoodRestriction
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary
  IntegralCurrentInclusions AdmissibleDeformationUP
  AdmissibleDeformationImageMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationImage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation D := (fun p => @current_space R h2 k FullY hFullY p).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation W := (admissible_domain u).
Local Notation hW := (@admissible_domain_interior R n u hu).
Local Notation hWFull := (fun (x : X) (_ : W x) => I).
Variable f : X -> Y.
Hypothesis hf : is_admissible_function u f.
Local Notation hImage := (fun (x : X) (_ : W x) => (I : FullY (f x))).
Local Notation hLocal := (@admissible_function_local R n k u f hf).
Local Notation S := (fun p (P : C p) =>
  @current_open_restriction R h2 n p W Full hW hFull hWFull P).
Local Notation Push := (fun p =>
  @CurrentFlatLipschitzPushforward.value R h2 n k p W FullY hW hFullY f
    hImage hLocal).
Local Notation spt :=
  (fun p (P : C p) => @current_support R h2 n Full hFull p P).

(** Source for [admissible_image]: the image f#P of Federer 4.2.2,
    p. 397, for P with spt P in {u > 0}, by 4.1.14, p. 371, applied on
    the open set {u > 0}. *)
Definition admissible_image p (P : C p) : D p :=
  match pselect (@is_flat_current R h2 n p W hW (S p P)) with
  | left h => Push p (S p P) h
  | right _ => 0
  end.

(** Source for [admissible_image_value]: the image is the 4.1.14
    pushforward of the restriction to {u > 0}, Federer 4.2.2, p. 397. *)
Lemma admissible_image_value p (P : C p)
    (h : @is_flat_current R h2 n p W hW (S p P)) :
  admissible_image P = Push p (S p P) h.
Proof.
rewrite /admissible_image; case: pselect=> [h'|//].
by rewrite (Prop_irrelevance h' h).
Qed.

(** Source for [admissible_restriction_flat]: a flat current with
    support in {u > 0} has a flat restriction to {u > 0}, by 4.1.13,
    supporting Federer 4.2.2, p. 397. *)
Lemma admissible_restriction_flat p (P : C p) :
  @is_flat_current R h2 n p Full hFull P -> spt p P `<=` W ->
  @is_flat_current R h2 n p W hW (S p P).
Proof.
move=> hP hS.
exact: (@flat_current_support_neighbourhood_restriction R h2 n p Full W hFull
  hW hWFull P hP hS).1.
Qed.

(** Source for [admissible_image_flat_value]: the value of the image
    of a flat current with support in {u > 0}, Federer 4.2.2, p. 397. *)
Lemma admissible_image_flat_value p (P : C p)
    (hP : @is_flat_current R h2 n p Full hFull P) (hS : spt p P `<=` W) :
  admissible_image P = Push p (S p P) (admissible_restriction_flat hP hS).
Proof. exact: admissible_image_value. Qed.

(** Source for [admissible_image_sub]: f#(P - Q) = f#P - f#Q for flat P
    and Q with supports in {u > 0}, by the linearity of 4.1.14,
    Federer 4.2.2, p. 397. *)
Lemma admissible_image_sub p (P Q : C p) :
  @is_flat_current R h2 n p W hW (S p P) ->
  @is_flat_current R h2 n p W hW (S p Q) ->
  admissible_image (P - Q) = admissible_image P - admissible_image Q.
Proof.
move=> hP hQ.
have hPQ : @is_flat_current R h2 n p W hW (S p (P - Q)).
  rewrite raddfB -[_ - _]addrC -scaleN1r.
  exact: flat_current_linear_combination.
rewrite (admissible_image_value hPQ) (admissible_image_value hP).
rewrite (admissible_image_value hQ).
have hEq : S p (P - Q) = S p P - S p Q by rewrite raddfB.
have hPQ' : @is_flat_current R h2 n p W hW (S p P - S p Q) by rewrite -hEq.
rewrite (@current_flat_lipschitz_pushforward_congruence R h2 n k p W FullY hW
  hFullY f hImage hLocal _ _ hPQ hPQ' hEq).
exact: current_flat_lipschitz_pushforward_subtract.
Qed.

(** Source for [admissible_image_support]: spt f#P is contained in
    f[W cap spt P], by 4.1.14 and the support of the restriction,
    Federer 4.2.2, p. 397. *)
Lemma admissible_image_support p (P : C p) :
  @is_flat_current R h2 n p W hW (S p P) ->
  @current_support R h2 k FullY hFullY p (admissible_image P) `<=`
    f @` (W `&` spt p P).
Proof.
move=> h; rewrite (admissible_image_value h)=> y.
move=> /current_flat_lipschitz_pushforward_support [x hx <-].
exists x=> //.
by rewrite -(@current_open_restriction_support R h2 n p W Full hW hFull hWFull).
Qed.

(** Source for [admissible_image_normal]: f#P is normal for normal P
    with spt P in {u > 0}, by 4.1.14, Federer 4.2.2, pp. 397-398. *)
Lemma admissible_image_normal p (P : C p) :
  @is_normal_current R h2 n Full hFull p P -> spt p P `<=` W ->
  @is_normal_current R h2 k FullY hFullY p (admissible_image P).
Proof.
move=> hN hS.
have hNW := @current_normal_neighbourhood_restriction R h2 n W Full hW hFull
  hWFull p P hN hS.
have hFlat := (normal_current_flat_finite_mass hNW).1.
rewrite (admissible_image_value hFlat).
exact: current_flat_lipschitz_pushforward_normal.
Qed.

(** Source for [admissible_image_boundary]: d f#P = f#(dP) for flat P
    with flat boundary and spt P in {u > 0}, by 4.1.14, Federer 4.2.2,
    p. 397. *)
Lemma admissible_image_boundary p (P : C p.+1) :
  @is_flat_current R h2 n p.+1 Full hFull P ->
  @is_flat_current R h2 n p Full hFull
    (@current_boundary R h2 n p Full hFull P) ->
  spt p.+1 P `<=` W ->
  @current_boundary R h2 k p FullY hFullY (admissible_image P) =
    admissible_image (@current_boundary R h2 n p Full hFull P).
Proof.
move=> hP hBP hS.
have hSB : spt p (@current_boundary R h2 n p Full hFull P) `<=` W.
  by move=> x hx; apply: hS; exact: current_boundary_support_subset hx.
have hF := admissible_restriction_flat hP hS.
have hFB := admissible_restriction_flat hBP hSB.
rewrite (admissible_image_value hF) (admissible_image_value hFB).
have hEq :=
  @current_open_restriction_boundary R h2 n p W Full hW hFull hWFull P.
have hFB' : @is_flat_current R h2 n p W hW
    (@current_boundary R h2 n p W hW (S p.+1 P)) by rewrite -hEq.
rewrite (@current_flat_lipschitz_pushforward_boundary R h2 n k p W FullY hW
  hFullY f hImage hLocal _ hF hFB').
apply: current_flat_lipschitz_pushforward_congruence.
by rewrite hEq.
Qed.
End AdmissibleDeformationImage.
