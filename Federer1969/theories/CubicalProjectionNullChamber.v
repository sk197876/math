(** Federer (1969), 4.2.12, printed p. 409, the deterministic part of
    the proof. Let 0 < m < n, let rho be the central projection of 4.2.4
    with centre U = {x : x_i = 0 for i <= m+1} and screen
    {x : x_i = 1 for i >= m+1}, so that sigma_m | B = rho | B on
    B ~ W''_(n-m-1), 4.2.6, p. 404. For xi in Xi, an affine isometry h
    with linear part L and h(c') = c, and x = xi(y) with y in B, the
    point sigma_m(x) is the image under xi o tau_(c-c') of the value at
    h^{-1}(y) of the projection with centre h^{-1}(U), whose formula
    (4.2.4) uses alpha o L and beta o L. Hence
    sigma_m[g(E) /\ xi(B) /\ dmn sigma_m] is contained in an isometric
    image of central_image c' (alpha o L) (beta o L) E, where h is
    xi^{-1} o g. Indices are 0-based: x_(m+1) is x k with k = m. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm FiniteCoordinates TensorUP
  CentralProjectionDifferential CentralProjectionCoordinate
  ProjectionNullImageCore CubicalRetraction CubicalRetractionSymmetry
  CubicalRetractionCentral CubicalRetractionChambers.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalProjectionChamber.
Variable R : realType.
Variables n m : nat.
Hypothesis hmn : (m < n)%N.
Local Notation X := (R_n R n).
Local Notation k := (Ordinal hmn).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n m).
Local Notation B := (@cubical_chamber R n).
Local Notation Xi := (@cubical_symmetry_group R n).
Local Notation c0 := (@central_coordinate_centre R n m).
Local Notation alpha0 := (@central_coordinate_alpha R n m hmn).
Local Notation beta0 := (@central_coordinate_beta R n m).

(** Source for [cubical_chamber_central]: sigma_m(xi(y)) =
    xi(rho(y)) for xi in Xi, y in B and y_(m+1) > 0, where rho is the
    central projection with centre U given by the formula of 4.2.4,
    Federer 4.2.6, p. 404, as used in 4.2.12, p. 409. *)
Lemma cubical_chamber_central xi y : Xi xi -> B y -> 0 < y k ->
  sigma (xi y) = xi (central_projection_map c0 alpha0 beta0 y).
Proof.
move=> hxi hy hk.
rewrite (federer_4_2_6_retraction_symmetry_chamber hxi hy hk).
by rewrite central_coordinate_formula ?gt_eqF.
Qed.

(** Source for [cubical_domain_chamber]: every x with u_m(x) > 0 is
    xi(y) for some xi in Xi and y in B with y_(m+1) > 0, by
    R^n = U{xi(B) : xi in Xi}, Federer 4.2.6, p. 404, and u_m(y) =
    y_(m+1) for y in B; supporting 4.2.12, p. 409. *)
Lemma cubical_domain_chamber x : 0 < u m x ->
  exists xi, Xi xi /\ exists y, [/\ B y, 0 < y k & xi y = x].
Proof.
move=> hx.
have : [set: X] x by [].
rewrite federer_4_2_6_symmetry_cover=> -[xi hxi [y hy hyx]].
exists xi; split=> //; exists y; split=> //.
have [_ _ hu _] := hxi.
move: hx; rewrite -hyx hu; last exact: ltnW.
by rewrite (federer_4_2_6_weight_chamber k hy).
Qed.

(** Source for [cubical_central_affine]: for an affine map h with
    linear part L and h(c') = c the projection with centre V, given by
    c, alpha, beta, satisfies f(h(e)) = c - c' + g(e), where g is the
    projection given by c', alpha o L, beta o L (centre h^{-1}(V)),
    Federer 4.2.4, p. 401, as used in 4.2.12, p. 409. *)
Lemma cubical_central_affine (L : {linear X -> X}) (h : X -> X) (c c' e : X)
    (alpha : {linear X -> R^o}) (beta : {linear X -> X}) :
  (forall x, h x = h 0 + L x) -> h c' = c ->
  h e - c = L (e - c') /\
  central_projection_map c alpha beta (h e) = c - c' +
    central_projection_map c' (linear_comp alpha L) (linear_comp beta L) e.
Proof.
move=> hL hc.
have he : h e - c = L (e - c').
  by rewrite -hc (hL e) (hL c') linearB opprD addrACA subrr add0r.
split=> //.
rewrite /central_projection_map /linear_comp /= he.
by rewrite addrA subrK.
Qed.

(** Source for [cubical_chamber_image]: sigma_m[g(E) /\ xi(B) /\ dmn
    sigma_m] is contained in (xi o tau_(c-c'))[central_image c'
    (alpha o L) (beta o L) E] whenever xi in Xi, xi^{-1} o g = h is
    affine with linear part L, and h(c') = c, Federer 4.2.12, p. 409:
    "sigma_m | xi(B) = xi o rho o xi^{-1}". *)
Lemma cubical_chamber_image (xi eta g : X -> X) (L : {linear X -> X})
    (c' : X) (E : set X) :
  Xi xi -> cancel xi eta -> (forall x, eta (g x) = eta (g 0) + L x) ->
  eta (g c') = c0 ->
  sigma @` [set x | (g @` E) x /\ (xi @` B) x /\ 0 < u m x] `<=`
    (fun w => xi (c0 - c' + w)) @`
      central_image c' (linear_comp alpha0 L) (linear_comp beta0 L) E.
Proof.
move=> hxi hxe hL hc _ [x [[e hE <-] [[y hy hyx] hux]] <-].
have [_ _ hu _] := hxi.
have hk : 0 < y k.
  move: hux; rewrite -hyx hu; last exact: ltnW.
  by rewrite (federer_4_2_6_weight_chamber k hy).
have hye : y = eta (g e) by rewrite -hyx hxe.
have [he hf] := @cubical_central_affine L (eta \o g) c0 c' e alpha0 beta0
  hL hc.
rewrite -hyx (cubical_chamber_central hxi hy hk) hye /= hf.
exists (central_projection_map c' (linear_comp alpha0 L)
  (linear_comp beta0 L) e)=> //.
exists e=> //; split=> //.
rewrite /linear_comp /= -he central_coordinate_alpha_shift /= -hye.
by rewrite gt_eqF.
Qed.

End CubicalProjectionChamber.
