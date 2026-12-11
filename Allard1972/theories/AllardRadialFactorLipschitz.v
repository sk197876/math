(** Allard (1972), proof of 5.1(1), p. 445.
    The weighted integrating factor is Lipschitz on the compact
    positive interval when the logarithmic primitive is Lipschitz. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra ring.
From Federer Require Import RealMetricBackground RealExponentialUP RealExponentialSealed
  RealExponentialDifferential.
From Allard Require Import AllardRadialIntegratingFactor AllardRadialFactorDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialFactorLipschitz.
Variable R : realType.
Local Notation S := (real_line_metric R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation exp_laws := (@RealExponential.laws R).

Local Lemma exponential_upper b x : x <= b -> 0 < exp x <= exp b.
Proof.
move=> xb; apply/andP; split; first exact: real_exponential_positive exp_laws x.
by rewrite leNgt (real_exponential_strict_order exp_laws) -leNgt.
Qed.

Local Lemma exponential_lipschitz_below b x y :
  x <= b -> y <= b -> `|exp x-exp y| <= (4*exp b) * `|x-y|.
Proof.
move=> xb yb.
have /andP [x0 x_upper] := exponential_upper xb.
have /andP [y0 y_upper] := exponential_upper yb.
have b0 := real_exponential_positive exp_laws b.
case: (lerP `|x-y| (1/2))=> small.
- pose d := x-y.
  have remainder := @real_exponential_quadratic_remainder R d small.
  have doubled : `|exp d-1| <= 2 * `|d|.
    rewrite -[exp d-1](subrK d).
    apply: le_trans (ler_normD _ _) _.
    apply: le_trans (lerD remainder (lexx `|d|)) _.
    have square : d^+2 = `|d|^+2 by rewrite -normrX ger0_norm ?sqr_ge0.
    rewrite square expr2.
    have h := ler_wpM2r (normr_ge0 d) small.
    lra.
  have difference : exp x-exp y = exp y*(exp d-1).
    rewrite mulrBr mulr1 -(real_exponential_add exp_laws) /d.
    by rewrite [y+(x-y)]addrC subrK.
  rewrite difference normrM (gtr0_norm y0).
  apply: le_trans (ler_wpM2l (ltW y0) doubled) _.
  have twice := ler_wpM2r (ler0n R 2) y_upper.
  have compare : exp y*2 <= 4*exp b by lra.
  change (exp y*(2 * `|d|) <= (4*exp b) * `|d|).
  have -> : exp y*(2 * `|d|) = (exp y*2) * `|d| by ring.
  exact (@ler_wpM2r R `|d| (normr_ge0 d) _ _ compare).
- have bound : `|exp x-exp y| <= 2*exp b.
    apply: le_trans (ler_normB _ _) _.
    rewrite (gtr0_norm x0) (gtr0_norm y0).
    apply: le_trans (lerD x_upper y_upper) _; lra.
  apply: le_trans bound _.
  have h := ler_wpM2l (ltW b0) (ltW small).
  lra.
Qed.

Local Lemma unit_interval_power_bound k (x y : R) :
  0 <= x <= 1 -> 0 <= y <= 1 -> `|x^+k-y^+k| <= k%:R * `|x-y|.
Proof.
move=> /andP [x0 x1] /andP [y0 y1]; elim: k=> [|k induction].
  by rewrite !expr0 subrr normr0 mul0r.
have difference : x^+k.+1-y^+k.+1 = x*(x^+k-y^+k)+(x-y)*y^+k by rewrite !exprS; ring.
rewrite difference; apply: le_trans (ler_normD _ _) _.
rewrite !normrM (ger0_norm x0) (ger0_norm (exprn_ge0 _ y0)).
rewrite mulrSr mulrDl mul1r.
apply: lerD.
- apply: le_trans (ler_wpM2r (normr_ge0 (x^+k-y^+k)) x1) _.
  by rewrite mul1r.
- have power_le_one : y^+k <= 1 by rewrite exprn_ile1.
  have compare := @ler_wpM2l R `|x-y| (normr_ge0 (x-y)) _ _ power_le_one.
  by rewrite mulr1 in compare.
Qed.

Local Lemma inverse_powers_lipschitz (k : nat) (r x y : R) :
  0 < r -> r <= x -> r <= y ->
  `|(x^+k)^-1-(y^+k)^-1| <= ((k%:R/r)*(r^+k)^-1) * `|x-y|.
Proof.
move=> r0 rx ry.
have x0 := lt_le_trans r0 rx.
have y0 := lt_le_trans r0 ry.
have C0 : 0 < r^+k by rewrite exprn_gt0.
have bound z : 0 < z -> r <= z -> 0 <= r/z <= 1.
  by move=> z0 rz; apply/andP; split; [rewrite divr_ge0 ?ltW | rewrite ler_pdivrMr ?mul1r].
have h := @unit_interval_power_bound k (r/x) (r/y) (bound x x0 rx) (bound y y0 ry).
have left_value z : (r/z)^+k = r^+k*(z^+k)^-1 by rewrite exprMn exprVn.
rewrite !left_value -mulrBr normrM (gtr0_norm C0) in h.
have ratio : r/x-r/y = (r*(y-x))/(x*y).
  by field; rewrite ?(gt_eqF x0) ?(gt_eqF y0).
have ratio_bound : `|r/x-r/y| <= `|x-y|/r.
  have compare := ler_pM (ltW r0) (ltW r0) rx ry.
  have inv_compare : (x*y)^-1 <= (r*r)^-1.
    have pos_xy : x*y \in Num.pos by rewrite posrE mulr_gt0.
    have pos_rr : r*r \in Num.pos by rewrite posrE mulr_gt0.
    rewrite (lef_pV2 pos_xy pos_rr).
    exact: compare.
  have scale_bound := @ler_wpM2l R r (ltW r0) _ _ inv_compare.
  have simplify : r*(r*r)^-1 = r^-1.
    by rewrite invfM mulrA mulfV ?gt_eqF // mul1r.
  rewrite simplify in scale_bound.
  have value : `|r/x-r/y| = (r*(x*y)^-1) * `|x-y|.
    rewrite ratio !normrM normrV ?unitfE ?mulf_neq0 ?gt_eqF //.
    rewrite (gtr0_norm r0) (gtr0_norm (mulr_gt0 x0 y0)) (distrC y x).
    by ring.
  rewrite value [`|x-y|/r]mulrC.
  exact (@ler_wpM2r R `|x-y| (normr_ge0 _) _ _ scale_bound).
have inverse_nonnegative : 0 <= (r^+k)^-1 by rewrite invr_ge0 ltW.
have scaled := ler_wpM2l inverse_nonnegative h.
rewrite mulrA mulVf ?gt_eqF // mul1r in scaled.
apply: le_trans scaled _.
have larger := ler_wpM2l (ler0n R k) ratio_bound.
have hh := ler_wpM2l inverse_nonnegative larger.
have rhs : (r^+k)^-1 * (k%:R * (`|x-y|/r)) = k%:R/r/(r^+k) * `|x-y| by ring.
by rewrite rhs in hh.
Qed.

Variables (k : nat) (r s L : R) (u : S -> R).
Local Notation h := (fun t : S => t * @allard_radial_factor R k u t).

Theorem allard_radial_weighted_factor_lipschitz :
  0 < r -> r <= s -> 0 <= L ->
  (forall x y : S, r <= x <= s -> r <= y <= s -> `|u x-u y| <= L * `|x-y|) ->
  exists C : R, 0 <= C /\ forall x y : S, r <= x <= s -> r <= y <= s ->
    `|h x-h y| <= C * `|x-y|.
Proof.
move=> r0 rs L0 primitive_bound.
pose B := u r+L*(s-r).
pose X0 := (r^+k)^-1.
pose E0 := exp B.
pose P0 := (k%:R/r)*X0.
have X0_nonnegative : 0 <= X0 by rewrite /X0 invr_ge0 exprn_ge0 ?ltW.
have E0_nonnegative := ltW (real_exponential_positive exp_laws B).
have P0_nonnegative : 0 <= P0 by rewrite /P0 mulr_ge0 ?X0_nonnegative ?divr_ge0 ?ler0n ?ltW.
have u_upper (x : S) : r <= x <= s -> u x <= B.
  move=> hx; have /andP [rx xs] := hx.
  have h := primitive_bound x r hx (introT andP (conj (lexx r) rs)).
  have xr : 0 <= x-r by rewrite subr_ge0.
  rewrite (ger0_norm xr) in h.
  have bound := le_trans (ler_norm (u x-u r)) (le_trans h (ler_wpM2l L0 (lerB xs (lexx r)))).
  by rewrite /B lerBlDr addrC in bound.
have value (x : S) : r <= x -> h x = (x^+k)^-1 * exp (u x).
  move=> rx; have positive := lt_le_trans r0 rx.
  by rewrite allard_radial_weighted_factor // allard_radial_integrating_factor_power.
have power_upper (x : S) : r <= x -> 0 <= (x^+k)^-1 <= X0.
  move=> rx; have x0 := lt_le_trans r0 rx.
  apply/andP; split; first by rewrite invr_ge0 exprn_ge0 ?ltW.
  have pos_x : x^+k \in Num.pos by rewrite posrE exprn_gt0.
  have pos_r : r^+k \in Num.pos by rewrite posrE exprn_gt0.
  rewrite /X0 (lef_pV2 pos_x pos_r).
  exact (@lerXn2r R k r x (ltW r0) (ltW x0) rx).
exists (P0*E0+X0*((4*E0)*L)); split.
- exact: addr_ge0 (mulr_ge0 P0_nonnegative E0_nonnegative)
    (mulr_ge0 X0_nonnegative (mulr_ge0 (mulr_ge0 (ler0n R 4) E0_nonnegative) L0)).
- move=> x y hx hy.
  have /andP [rx xs] := hx.
  have /andP [ry ys] := hy.
  have /andP [xp0 xp] := power_upper x rx.
  have /andP [ye0 ye] := @exponential_upper B (u y) (u_upper y hy).
  have power_change := @inverse_powers_lipschitz k r x y r0 rx ry.
  have exp_change := @exponential_lipschitz_below B (u x) (u y) (u_upper x hx) (u_upper y hy).
  have exp_bound := le_trans exp_change
    (ler_wpM2l (mulr_ge0 (ler0n R 4) E0_nonnegative) (primitive_bound x y hx hy)).
  rewrite (value x rx) (value y ry).
  have step : (x^+k)^-1 * exp (u x)-(y^+k)^-1 * exp (u y) =
      ((x^+k)^-1-(y^+k)^-1)*exp (u y)+(x^+k)^-1*(exp (u x)-exp (u y)) by ring.
  rewrite step; apply: le_trans (ler_normD _ _) _.
  rewrite !normrM (gtr0_norm ye0) (ger0_norm xp0) mulrDl.
  apply: lerD.
  + rewrite (mulrAC P0 E0 `|x-y|).
    exact: ler_pM (normr_ge0 _) (ltW ye0) power_change ye.
  + have bound_product := ler_pM xp0 (normr_ge0 _) xp exp_bound.
    have coefficient : X0 * ((4*E0)*(L * `|x-y|)) = (X0*((4*E0)*L)) * `|x-y| by ring.
    by rewrite coefficient in bound_product.
Qed.

End RadialFactorLipschitz.
