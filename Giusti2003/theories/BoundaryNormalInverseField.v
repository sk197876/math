(** Giusti (2003), Theorem 10.3, p. 353, (10.12).
    The inverse of the normal block preserves the Lipschitz
    dependence of the coefficients, with two inverse norm factors.
    The symbol in the unit normal inherits the coefficient bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP Bilinear InnerNorm EuclideanRankOneInner EuclideanHomInnerCharts HilbertFormCompactness RealNormUP
  FiniteCoordinates EuclideanCoordinateHom SphereIntegralParametric NormInversePerturbation
  EllipticSystemForms EllipticEnergyComparison EllipticSymbolOperator SymmetricForms SymmetricOperatorNorm.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalInverseField.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation e := (@coordinate_basis R n.+1 ord0).
Variable U : set X.
Variable A : X -> S_m H R^o 2.
Local Notation S x := (elliptic_symbol_hom (A x) e).

Lemma giusti_10_3_normal_symbol_difference (L : R) x y :
  0 <= L ->
  (symmetric_operator_norm GH.1 (fun r : R^o => (`|r|)%R) (A x-A y)%R <=
    (L*NX (x-y))%:E)%E ->
  forall w, NY (S x w-S y w) <= (L*NX (x-y))*NY w.
Proof.
move=> hL hA w.
pose d := S x w-S y w.
case: (eqVneq d 0)=> [h0|hNZ].
  change (NY d <= (L*NX (x-y))*NY w).
  by rewrite h0 inner_norm0 !mulr_ge0 ?inner_norm_nonnegative.
have hPos : 0 < NY d by rewrite inner_norm_gt0.
have hPair :=
  @elliptic_form_value_bound R H (inner_norm hH) GH (A x-A y) _ hA
    (@euclidean_rank_one_hom R n.+1 k e w) (@euclidean_rank_one_hom R n.+1 k e d).
rewrite !rank_one_norm coordinate_basis_inner_norm !mul1r in hPair.
have hd : elliptic_form_value (A x-A y)
    (@euclidean_rank_one_hom R n.+1 k e w) (@euclidean_rank_one_hom R n.+1 k e d) =
    (NY d)^+2.
  rewrite elliptic_form_value_sub -!elliptic_symbol_pairing.
  rewrite -!elliptic_symbol_homE -(bilBl (inner_bilinear hY)).
  change (euclidean_inner_product d d = (NY d)^+2).
  exact: esym (inner_norm_sqr hY d).
have h := le_trans (ler_norm _) hPair.
rewrite hd expr2 ler_pM2r // in h.
Qed.

Local Theorem giusti_10_3_normal_inverse_field_of_symbol (c M L : R) :
  0 < c -> 0 <= L ->
  (forall x, U x -> (symmetric_operator_norm GH.1 (fun r : R^o => (`|r|)%R) (A x) <= M%:E)%E) ->
  (forall x, U x -> is_strong_ellipticity_bound (A x) c) ->
  (forall x y, U x -> U y -> forall w, NY (S x w-S y w) <= (L*NX (x-y))*NY w) ->
  exists J : X -> Hom Y Y,
    (forall x, U x -> cancel (S x) (J x) /\ cancel (J x) (S x) /\
      forall w, NY (J x w) <= c^-1*NY w) /\
    forall x y, U x -> U y -> forall w,
      NY (J x w-J y w) <= ((c^-1)^+2*L)*NX (x-y)*NY w.
Proof.
move=> hc hL hM hStrong hLip.
have hInv x : exists J : Hom Y Y, U x ->
  cancel (S x) J /\ cancel J (S x) /\ forall w, NY (J w) <= c^-1*NY w.
  case: (pselect (U x))=> hx; last by exists 0; contradiction.
  have [hUp [hInj [J [hLeft [hRight hN]]]]] := @federer_5_2_11_symbol_unit R n.+1 k (A x) M c
    (@hM x hx) (@hStrong x hx) e (@coordinate_basis_inner_norm R n.+1 ord0).
  exists J=> _; split; first by move=> w; rewrite elliptic_symbol_homE; exact: hLeft.
  by split=> // w; rewrite elliptic_symbol_homE; exact: hRight.
have [J hJ] := choice hInv.
exists J; split=> // x y hx hy w.
have hCx : 0 <= c^-1 by rewrite invr_ge0 ltW.
have hD : 0 <= L*NX (x-y) by rewrite mulr_ge0 ?inner_norm_nonnegative.
have [hXLeft [hXRight hXN]] := hJ x hx.
have [hYLeft [hYRight hYN]] := hJ y hy.
have h := @norm_inverse_difference_bound R Y Y NY NY GY
  (S y) (S x) (J y) (J x) c^-1 c^-1 (L*NX (x-y))
  hCx hD hYRight hXLeft hYN hXN (@hLip x y hx hy) w.
have eBound : (c^-1*(L*NX (x-y))*c^-1)*NY w =
    ((c^-1)^+2*L)*NX (x-y)*NY w by ring.
by rewrite eBound in h.
Qed.
Theorem giusti_10_3_normal_inverse_field (c M L : R) :
  0 < c -> 0 <= L ->
  (forall x, U x -> (symmetric_operator_norm GH.1 (fun r : R^o => (`|r|)%R) (A x) <= M%:E)%E) ->
  (forall x, U x -> is_strong_ellipticity_bound (A x) c) ->
  (forall x y, U x -> U y ->
    (symmetric_operator_norm GH.1 (fun r : R^o => (`|r|)%R) (A x-A y)%R <=
      (L*NX (x-y))%:E)%E) ->
  exists J : X -> Hom Y Y,
    (forall x, U x -> cancel (S x) (J x) /\ cancel (J x) (S x) /\
      forall w, NY (J x w) <= c^-1*NY w) /\
    forall x y, U x -> U y -> forall w,
      NY (J x w-J y w) <= ((c^-1)^+2*L)*NX (x-y)*NY w.
Proof.
move=> hc hL hM hStrong hLip.
apply: (@giusti_10_3_normal_inverse_field_of_symbol c M L hc hL hM hStrong)=> x y hx hy.
exact: (@giusti_10_3_normal_symbol_difference L x y hL (hLip x y hx hy)).
Qed.
Theorem giusti_10_3_normal_inverse_entries (c M L : R) :
  0 < c -> 0 <= L ->
  (forall x, U x -> (symmetric_operator_norm GH.1 (fun r : R^o => (`|r|)%R) (A x) <= M%:E)%E) ->
  (forall x, U x -> is_strong_ellipticity_bound (A x) c) ->
  (forall x y, U x -> U y ->
    (symmetric_operator_norm GH.1 (fun r : R^o => (`|r|)%R) (A x-A y)%R <=
      (L*NX (x-y))%:E)%E) ->
  exists J : X -> Hom Y Y,
    (forall x, U x -> cancel (S x) (J x) /\ cancel (J x) (S x) /\
      forall w, NY (J x w) <= c^-1*NY w) /\
    (forall x (i j : 'I_k), U x -> `|J x (@coordinate_basis R k j) i| <= c^-1) /\
    forall x y (i j : 'I_k), U x -> U y ->
      `|J x (@coordinate_basis R k j) i-J y (@coordinate_basis R k j) i| <=
      ((c^-1)^+2*L)*NX (x-y).
Proof.
move=> hc hL hM hStrong hLip.
have [J [hJ hVar]] := @giusti_10_3_normal_inverse_field c M L hc hL hM hStrong hLip.
exists J; split=> //; split.
- move=> x i j hx.
  have hi := @euclidean_coordinate_bound R k (J x (@coordinate_basis R k j)) i.
  have h := (@hJ x hx).2.2 (@coordinate_basis R k j).
  rewrite coordinate_basis_inner_norm mulr1 in hi.
  rewrite coordinate_basis_inner_norm mulr1 in h.
  exact (le_trans hi h).
move=> x y i j hx hy.
have hi := @euclidean_coordinate_bound R k
  (J x (@coordinate_basis R k j)-J y (@coordinate_basis R k j)) i.
have h := @hVar x y hx hy (@coordinate_basis R k j).
rewrite !ffunE coordinate_basis_inner_norm mulr1 in hi.
rewrite coordinate_basis_inner_norm mulr1 in h.
exact (le_trans hi h).
Qed.
End NormalInverseField.
