(** MK2, Lemma 9.13, eq:tilde-v-bounds.
    Bound the value and the first two product-rule expressions
    of the comparison map on the support of the scaled cutoff. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals lra ring.
From Federer Require Import RealNormUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DecayComparisonProductBounds.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY).
Variables (s cp c1 c2 L : R).
Local Notation cstar := ((1+c1+c2)*(3+cp)).
Variables (chi : R) (v : Y) (Dchi : X -> R) (D2chi : X -> X -> R)
  (Dv : X -> Y) (D2v : X -> X -> Y).

Theorem mk2_9_13_comparison_product_bounds :
  0 < s -> 0 <= cp -> 0 <= c1 -> 0 <= c2 -> 0 <= L ->
  cstar*L <= 1/16 ->
  0 <= chi <= 1 -> NY v <= cp*L*s ->
  (forall u, `|Dchi u| <= (c1/s)*NX u) ->
  (forall u w, `|D2chi u w| <= (c2/s^+2)*(NX u*NX w)) ->
  (forall u, NY (Dv u) <= L*NX u) ->
  (forall u w, NY (D2v u w) <= (L/(32*s))*(NX u*NX w)) ->
  [ /\ NY (chi *: v) <= s/16,
    (forall u, NY (Dchi u *: v+chi *: Dv u) <= (cstar*L)*NX u) &
    forall u w, NY (D2chi u w *: v+Dchi u *: Dv w+
        (Dchi w *: Dv u+chi *: D2v u w)) <= (cstar*L/s)*(NX u*NX w) ].
Proof.
move=> s0 cp0 c10 c20 L0 star_bound /andP [chi0 chi1] v_bound
  Dchi_bound D2chi_bound Dv_bound D2v_bound.
have s_ne : s != 0 by rewrite gt_eqF.
have inverse_0 : 0 <= s^-1 by rewrite invr_ge0 (ltW s0).
have ns0 u : 0 <= NX u := real_seminorm_nonnegative hNX.1 u.
have nt0 y : 0 <= NY y := real_seminorm_nonnegative hNY.1 y.
have scale c y : NY (c *: y) = `|c|*NY y := real_seminorm_scale hNY.1 c y.
have tri y z : NY (y+z) <= NY y+NY z := real_seminorm_triangle hNY.1 y z.
have unit_bound y : NY (chi *: y) <= NY y.
  have compare := ler_wpM2r (nt0 y) chi1.
  by move: compare; rewrite mul1r scale (ger0_norm chi0).
have cp_star : cp <= cstar by nra.
have first_star : c1*cp+1 <= cstar by nra.
have second_star : c2*cp+2*c1+1 <= cstar by nra.
split.
- apply: le_trans (unit_bound v) (le_trans v_bound _).
  have bound := le_trans (ler_wpM2r L0 cp_star) star_bound.
  by move: (ler_wpM2r (ltW s0) bound); rewrite div1r (mulrC (16:R)^-1 s).
- move=> u.
  have left : NY (Dchi u *: v) <= (c1*cp*L)*NX u.
    rewrite scale.
    apply: le_trans (ler_pM (normr_ge0 _) (nt0 v) (Dchi_bound u) v_bound) _.
    have -> : c1/s*NX u*(cp*L*s) = c1*cp*L*NX u by field.
    exact: lexx.
  have right := le_trans (unit_bound (Dv u)) (Dv_bound u).
  apply: le_trans (tri _ _) (le_trans (lerD left right) _).
  have equal : c1*cp*L*NX u+L*NX u = ((c1*cp+1)*L)*NX u by ring.
  have scaled := ler_wpM2r (ns0 u) (ler_wpM2r L0 first_star).
  by rewrite equal.
- move=> u w.
  have directions_0 : 0 <= NX u*NX w := mulr_ge0 (ns0 u) (ns0 w).
  have first : NY (D2chi u w *: v) <= (c2*cp*L/s)*(NX u*NX w).
    rewrite scale.
    apply: le_trans (ler_pM (normr_ge0 _) (nt0 v) (D2chi_bound u w) v_bound) _.
    have -> : c2/s^+2*(NX u*NX w)*(cp*L*s) = c2*cp*L/s*(NX u*NX w) by field.
    exact: lexx.
  have cross a b : NY (Dchi a *: Dv b) <= (c1*L/s)*(NX a*NX b).
    rewrite scale.
    apply: le_trans (ler_pM (normr_ge0 _) (nt0 (Dv b)) (Dchi_bound a) (Dv_bound b)) _.
    have -> : c1/s*NX a*(L*NX b) = c1*L/s*(NX a*NX b) by ring.
    exact: lexx.
  have last : NY (chi *: D2v u w) <= (L/s)*(NX u*NX w).
    apply: le_trans (unit_bound (D2v u w)) (le_trans (D2v_bound u w) _).
    have compare : L/(32*s) <= L/s.
      have scaling : L/(32*s) = (L/s)/32 by field.
      rewrite scaling ler_pdivrMr ?ltr0n //.
      have Ls0 : 0 <= L/s := mulr_ge0 L0 inverse_0.
      have factor : 1 <= (32:R) by rewrite ler1n.
      have times := ler_wpM2l Ls0 factor.
      by rewrite mulr1 in times.
    by move: (ler_wpM2r directions_0 compare).
  have cross' := cross w u.
  rewrite (mulrC (NX w) (NX u)) in cross'.
  apply: le_trans (tri _ _) _.
  apply: le_trans (lerD (tri _ _) (tri _ _)) _.
  apply: le_trans (lerD (lerD first (cross u w)) (lerD cross' last)) _.
  have -> : c2*cp*L/s*(NX u*NX w)+c1*L/s*(NX u*NX w)+
      (c1*L/s*(NX u*NX w)+L/s*(NX u*NX w)) =
      ((c2*cp+2*c1+1)*L/s)*(NX u*NX w) by ring.
  have scalar_bound := ler_wpM2r inverse_0 (ler_wpM2r L0 second_star).
  have scaled_bound := ler_wpM2r directions_0 scalar_bound.
  exact scaled_bound.
Qed.

End DecayComparisonProductBounds.
