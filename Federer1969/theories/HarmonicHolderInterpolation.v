(** Federer (1969), 5.2.5, pp. 539–540. Combine the
    pointwise and first differential bounds at the scale
    rho-r to give the Hölder estimate. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals topology ring.
From Federer Require Import HolderConstant RealPower RealPowerExponentOrder RealPowerDivision.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [harmonic_holder_from_diameter_and_slope]:
    the two distance cases in Federer 5.2.5, p. 540.
    For distances above the scale use the diameter
    bound, and for smaller distances use the slope. *)
Theorem harmonic_holder_from_diameter_and_slope (R : realType) (X Y : metricType R)
    (U : set X) (f : X -> Y) (D r delta : R) :
  0 <= D -> 0 < r -> 0 < delta -> delta <= 1 ->
  (forall x y, U x -> U y -> mdist (f x) (f y) <= D) ->
  (forall x y, U x -> U y -> mdist (f x) (f y) <= (D/r) * mdist x y) ->
  is_holder_bound U f delta (D / real_power r delta).
Proof.
move=> hD hr hd hd1 hDiameter hSlope.
have hR : 0 < real_power r delta := real_power_strictly_positive delta hr.
have hInv : 0 <= (real_power r delta)^-1 by rewrite invr_ge0; exact: ltW hR.
split; first exact: mulr_ge0 hD hInv.
move=> x y hx hy.
pose a := mdist x y.
have ha := mdist_ge0 x y.
have hEquality : (D/real_power r delta)*real_power a delta =
    D*(real_power a delta/real_power r delta) by ring.
change (mdist (f x) (f y) <= (D/real_power r delta)*real_power a delta).
rewrite hEquality.
case: (lerP r a)=> hCase.
- apply: (le_trans (hDiameter x y hx hy)).
  have hPower := @real_power_monotone R r a delta (ltW hr) hCase hd.
  have hQ : 1 <= real_power a delta / real_power r delta.
    by rewrite ler_pdivlMr // mul1r.
  have hScaled := ler_wpM2l hD hQ.
  by rewrite mulr1 in hScaled.
- apply: (le_trans (hSlope x y hx hy)).
  have hRatio : (D/r)*mdist x y = D*(a/r) by rewrite /a; ring.
  rewrite hRatio.
  have hQ0 : 0 <= a/r := divr_ge0 ha (ltW hr).
  have hQ1 : a/r <= 1.
    rewrite ler_pdivrMr // mul1r; exact: ltW hCase.
  have hPower : a/r <= real_power a delta / real_power r delta.
    rewrite -(@real_power_division R a r delta ha hr)
      -{1}(@real_power_one_exponent R (a/r) hQ0).
    exact: (@real_power_exponent_order_below_one R (a/r) delta 1 hQ0 hQ1 hd hd1).
  exact (ler_wpM2l hD hPower).
Qed.
