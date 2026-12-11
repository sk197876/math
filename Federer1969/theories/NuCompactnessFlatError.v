(** Federer (1969), 4.2.26, pp. 423–424, 427 and 432.
    The mass estimates for a modular deformation bound the
    flat error of its cubical term in a common compact. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet SmoothCompactNeighbourhoods
  CurrentSpaces CurrentBoundary
  CurrentSupportGeometry IntegralCurrentClassesUP
  FlatChainsModNuSize FlatChainsModNuCongruence FlatChainsModNuMass
  FlatChainsModNuMassApprox FlatChainsModNuBoundary FlatChainsModNuInterior.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_compactness_unscale_step_mass]:
    the degree powers in the estimates of Federer 4.2.9(2),
    p. 406, leave one factor of the mesh scale for each
    homotopy term, as used in 4.2.26, pp. 431–432. *)
Lemma nu_compactness_unscale_step_mass (R : realType)
    (x y : \bar R) (g e : R) d :
  0 < e ->
  (x * ((e ^+ d.+1)^-1)%:E <= g%:E * (y * ((e ^+ d)^-1)%:E))%E ->
  (x <= (g * e)%:E * y)%E.
Proof.
move=> he h.
have hPos : 0 < e ^+ d.+1 by rewrite exprn_gt0.
rewrite (lee_pdivrMr _ _ hPos) in h.
have eScale : (e ^+ d)^-1 * e ^+ d.+1 = e.
  by rewrite exprS mulrCA mulVf ?mulr1 // lt0r_neq0 ?exprn_gt0.
by rewrite -muleA -muleA -EFinM eScale [(y * e%:E)%E]muleC muleA -EFinM in h.
Qed.

Section NuCompactnessFlatError.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Variables nu m : nat.
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation IF d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation Fnu J d := (@nu_flat_size R h2 n Full hFull J nu d).
Local Notation Cong d := (@nu_congruent R h2 n Full hFull nu d).
Local Notation Mnu d := (@nu_mass R h2 n Full hFull nu d).
Local Notation Bd d := (@current_boundary R h2 n d Full hFull).
Local Notation spt d := (@current_support R h2 n Full hFull d).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).

(** Source for [nu_compactness_deformation_flat_error]:
    if T is congruent to P plus Q plus the boundary of S,
    the mass bounds on Q and S give the flat bound on T
    minus P used in Federer 4.2.17, p. 415, and its
    modulo-nu variant on p. 432. All comparisons use a
    compact containing the congruence and the errors. *)
Lemma nu_compactness_deformation_flat_error (T P Q : C m) (S : C m.+1) :
  Cong m T (P + Q + Bd m S) -> IF m Q -> IF m.+1 S ->
  exists E : smooth_compact_set hNX Full,
    (Fnu E m (T - P) <= Mnu m Q + Mnu m.+1 S)%E.
Proof.
move=> [J hZero] hQ hS.
have [KQ hKQ] := hQ; have [KS hKS] := hS.
pose K := smooth_compact_union J (smooth_compact_union KQ KS).
have [E hE] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) Full hFull K.
have hJI x : car J x -> car E x.
  move=> hx; apply: (@norm_domain_interior_member R X NX hNX (car E) x).
  apply: hE; by left.
have hQI x : spt m Q x -> Int (car E) x.
  move=> hx; apply: hE; right; left.
  exact: (nu_flat_support_in hKQ hx).
have hSI x : spt m.+1 S x -> Int (car E) x.
  move=> hx; apply: hE; right; right.
  exact: (nu_flat_support_in hKS hx).
have hQBound := @federer_4_2_26_mass_flat_le R h2 n Full hFull nu E m
  Q hQ hQI.
have hSBound := @federer_4_2_26_mass_flat_le R h2 n Full hFull nu E m.+1
  S hS hSI.
have hEZ : Fnu E m (T - (P + Q + Bd m S)) = 0%E.
  have hLe := @nu_flat_size_mono R h2 n Full hFull nu J E m
    (T - (P + Q + Bd m S)) hJI.
  rewrite hZero in hLe.
  by apply/eqP; rewrite eq_le hLe nu_flat_size_nonnegative.
exists E.
have -> : T - P = (T - (P + Q + Bd m S)) + (Q + Bd m S).
  rewrite -[P + Q + Bd m S]addrA opprD.
  by rewrite (addrA T (- P) (- (Q + Bd m S))) subrK.
apply: le_trans (@nu_flat_size_add_any R h2 n Full hFull nu E m _ _) _.
rewrite hEZ add0e.
apply: le_trans (@nu_flat_size_add_any R h2 n Full hFull nu E m _ _) _.
apply: leeD hQBound _.
exact: le_trans (@federer_4_2_26_boundary_bound R h2 n Full hFull E nu m S)
  hSBound.
Qed.
End NuCompactnessFlatError.
