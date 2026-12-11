(** Federer (1969), 4.1.28, p. 386, implication
    (4) to (5): differentiation of the scalar
    multiplicity against the density-one Hausdorff
    carrier gives the actual current density.
    This supporting elementary limit rule retains
    all positive radii and derives finiteness
    near zero from the original finite limits. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal lra.
From Federer Require Import PositiveRadiusLimits PositiveRadiusLimitBounds
  PositiveRadiusFiniteApproximation PositiveRadiusLowerApproximation
  ExtendedScaledErrorBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

(** Source for [finite_nonnegative_unit_product_error]:
    the finite scalar product estimate supporting
    the density calculation in 4.1.28,
    p. 386. No bound on the
    original measurable multiplicity is imposed. *)
Lemma finite_nonnegative_unit_product_error (R : realType) (a u v t : R) :
  (0 <= a)%R -> (0 <= u)%R -> (0 <= v)%R ->
  (0 < t <= 1)%R -> (a-t <= u <= a+t)%R ->
  (1-t <= v <= 1+t)%R ->
  (a-(a+2)*t <= u*v <= a+(a+2)*t)%R.
Proof.
move=> hA hU hV /andP[hT hT1] /andP[hUL hUU] /andP[hVL hVU].
have hOneLower : (0 <= 1-t)%R by lra.
have hOneUpper : (0 <= 1+t)%R by lra.
have hLower1 := ler_wpM2l hU hVL.
have hLower2 := ler_wpM2r hOneLower hUL.
have hUpper1 := ler_wpM2l hU hVU.
have hUpper2 := ler_wpM2r hOneUpper hUU.
have hSquare : (t*t <= t)%R.
  have h := ler_wpM2l (ltW hT) hT1; by rewrite mulr1 in h.
apply/andP; split; nra.
Qed.

(** Source for [positive_radius_finite_unit_product]:
    multiplication of the actual finite density
    quotient and the actual density-one carrier
    quotient in 4.1.28, p. 386.
    The functions may have infinite values at
    large radii. Their original small-radius
    upper and lower limits suffice. *)
Theorem positive_radius_finite_unit_product (R : realType)
    (f g : R -> \bar R) (a : R) :
  (0 <= a)%R ->
  (forall r, (0 < r)%R -> 0 <= f r) ->
  (forall r, (0 < r)%R -> 0 <= g r) ->
  positive_radius_upper_limit f = a%:E ->
  positive_radius_lower_limit f = a%:E ->
  positive_radius_upper_limit g = 1 ->
  positive_radius_lower_limit g = 1 ->
  positive_radius_upper_limit (fun r => f r*g r) = a%:E /\
  positive_radius_lower_limit (fun r => f r*g r) = a%:E.
Proof.
move=> hA hF hG hFU hFL hGU hGL.
have hSmall (e : R) (hE : (0 < e)%R) :
    exists d : R, (0 < d)%R /\ forall r, (0 < r < d)%R ->
      (a-e)%R%:E <= f r*g r /\ f r*g r <= (a+e)%R%:E.
  pose t := Num.min 1%R (e/(a+3))%R.
  have hDen : (0 < a+3)%R by lra.
  have hT : (0 < t)%R by rewrite /t lt_min ltr01 divr_gt0.
  have hT1 : (t <= 1)%R by rewrite /t ge_min lexx.
  have hTE : (t <= e/(a+3))%R by rewrite /t ge_min lexx orbT.
  have hScaled := ler_wpM2r (ltW hDen) hTE.
  rewrite divfK ?gt_eqF // in hScaled.
  have hGap : ((a+2)*t <= e)%R by nra.
  have hFUpper : positive_radius_upper_limit f <= a%:E by rewrite hFU.
  have hFLower : a%:E <= positive_radius_lower_limit f by rewrite hFL.
  have hGUpper : positive_radius_upper_limit g <= 1%R%:E by rewrite hGU.
  have hGLower : 1%R%:E <= positive_radius_lower_limit g by rewrite hGL.
  have [dFU [hDFU hFUpperSmall]] := positive_radius_upper_finite_approximation hFUpper hT.
  have [dFL [hDFL hFLowerSmall]] := positive_radius_lower_finite_approximation hFLower hT.
  have [dGU [hDGU hGUpperSmall]] := positive_radius_upper_finite_approximation hGUpper hT.
  have [dGL [hDGL hGLowerSmall]] := positive_radius_lower_finite_approximation hGLower hT.
  pose d := Num.min (Num.min dFU dFL) (Num.min dGU dGL).
  have hD : (0 < d)%R by rewrite /d !lt_min hDFU hDFL hDGU hDGL.
  exists d; split=> // r /andP[hR hRD].
  have hDF : (d <= Num.min dFU dFL)%R by rewrite /d ge_min lexx.
  have hDG : (d <= Num.min dGU dGL)%R by rewrite /d ge_min lexx orbT.
  have hRFU : (0 < r < dFU)%R.
    apply/andP; split=> //; apply: lt_le_trans hRD _.
    apply: le_trans hDF _; by rewrite ge_min lexx.
  have hRFL : (0 < r < dFL)%R.
    apply/andP; split=> //; apply: lt_le_trans hRD _.
    apply: le_trans hDF _; by rewrite ge_min lexx orbT.
  have hRGU : (0 < r < dGU)%R.
    apply/andP; split=> //; apply: lt_le_trans hRD _.
    apply: le_trans hDG _; by rewrite ge_min lexx.
  have hRGL : (0 < r < dGL)%R.
    apply/andP; split=> //; apply: lt_le_trans hRD _.
    apply: le_trans hDG _; by rewrite ge_min lexx orbT.
  have hFR0 := hF r hR.
  have hGR0 := hG r hR.
  have hFRUpper := hFUpperSmall r hRFU.
  have hFRLower := hFLowerSmall r hRFL.
  have hGRUpper := hGUpperSmall r hRGU.
  have hGRLower := hGLowerSmall r hRGL.
  have hFRFinite : f r \is a fin_num.
    rewrite (ge0_fin_numE hFR0).
    exact: le_lt_trans hFRUpper (ltry _).
  have hGRFinite : g r \is a fin_num.
    rewrite (ge0_fin_numE hGR0).
    exact: le_lt_trans hGRUpper (ltry _).
  have hFRValue : f r = (fine (f r))%:E by rewrite fineK.
  have hGRValue : g r = (fine (g r))%:E by rewrite fineK.
  rewrite hFRValue lee_fin in hFR0 hFRUpper hFRLower.
  rewrite hGRValue lee_fin in hGR0 hGRUpper hGRLower.
  have hTRange : (0 < t <= 1)%R by apply/andP; split.
  have hFRange : (a-t <= fine (f r) <= a+t)%R by apply/andP; split.
  have hGRange : (1-t <= fine (g r) <= 1+t)%R by apply/andP; split.
  have /andP[hProductLower hProductUpper] :=
    finite_nonnegative_unit_product_error hA hFR0 hGR0 hTRange hFRange hGRange.
  rewrite hFRValue hGRValue -EFinM; split; rewrite lee_fin; lra.
have hUpper : positive_radius_upper_limit (fun r => f r*g r) <= a%:E.
  apply: (@extended_upper_bound_from_scaled_errors R
    (positive_radius_upper_limit (fun r => f r*g r)) a 1%R (@ler01 R)) => e hE.
  have [d [hD hAt]] := hSmall e hE.
  rewrite mul1r.
  apply: (@positive_radius_upper_eventual_bound R (fun r => f r*g r)
    (a+e)%R%:E d hD) => r hR.
  exact: (hAt r hR).2.
have hLower : a%:E <= positive_radius_lower_limit (fun r => f r*g r).
  apply: positive_radius_lower_approximate_bound => e hE.
  have [d [hD hAt]] := hSmall e hE.
  exists d; split=> // r hR; exact: (hAt r hR).1.
have hOrder := positive_radius_limits_ordered (fun r => f r*g r).
split; apply/eqP; rewrite eq_le; apply/andP; split.
- exact hUpper.
- exact: le_trans hLower hOrder.
- exact: le_trans hOrder hUpper.
- exact hLower.
Qed.
