(** Federer 4.1.31(2), pp. 389–390, scope of the component comparison.
    These phase intervals belong to the independent counterexample discussed
    in the project errata. Their existence follows from the trigonometry
    already used for Federer's 3.2.7, p. 246. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra.
From Federer Require Import RealTrigonometryUP RealTrigonometrySealed
  RealSineCycleValues OscillationCycleGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section Cycles.
Variable R : realType.
Local Notation p := (@RealTrigonometry.half_period R).
Local Notation sine := (@RealTrigonometry.sine R).
Local Notation arc := (@RealTrigonometry.arcsine R).

(** Source for [reciprocal_sine_component_cycles]: auxiliary estimate
    for the local finiteness condition of 4.1.31(1), p. 389. On each of
    infinitely many disjoint intervals in (0,1/2], sine of the reciprocal
    reaches every height from zero to one. *)
Theorem reciprocal_sine_component_cycles :
  exists a b : nat -> R,
    (forall k, 0 < a k /\ a k <= b k /\ b k <= 1/2) /\
    (forall i j, (i < j)%N -> b j < a i) /\
    forall k y, 0 <= y -> y <= 1 -> exists x,
      a k <= x /\ x <= b k /\ sine (x^-1) = y.
Proof.
have [L [hLp hL]] := oscillation_cycle_offset_exists R.
have hp := real_trigonometry_pi_positive (@RealTrigonometry.laws R).
have hP2 : 0 < p/2 by rewrite divr_gt0 // ltr0n.
pose K (k : nat) := (L + L.+1 + k)%N.
pose c k := 2 * (K k)%:R * p.
have hCenter k : 2 < c k - p/2.
  have hK := mulr_ge0 (ler0n R k) (ltW hp).
  rewrite /c /K !natrD -[L.+1]addn1 natrD; nra.
have hLow k : 0 < c k - p/2 by have := hCenter k; lra.
have hHigh k : 0 < c k + p/2 by have := hCenter k; lra.
pose a k := (c k + p/2)^-1.
pose b k := (c k - p/2)^-1.
exists a,b; split.
- move=> k; split; first by rewrite /a invr_gt0.
  split.
  + rewrite /a /b (@lef_pV2 R _ _ (hHigh k) (hLow k)); lra.
  + have ht : (0 < 2 :> R) by rewrite ltr0n.
    rewrite /b div1r (@lef_pV2 R _ _ (hLow k) ht); exact: ltW (hCenter k).
- split.
  + move=> i j hij.
    have hNat : ((i.+1)%:R <= j%:R :> R) by rewrite ler_nat.
    rewrite -[i.+1]addn1 natrD in hNat.
    have hK := ler_wpM2r (ltW hp) hNat.
    rewrite /b /a (@ltf_pV2 R _ _ (hLow j) (hHigh i)) /c /K !natrD.
    nra.
  + move=> k y hy hy1.
    have hym : -1 <= y by lra.
    have [harlo harhi] := real_arcsine_range (@RealTrigonometry.laws R) hym hy1.
    have hphase : 0 < c k + arc y by have := hLow k; lra.
    exists (c k + arc y)^-1; split.
    * rewrite /a (@lef_pV2 R _ _ (hHigh k) hphase); lra.
    * split.
      -- rewrite /b (@lef_pV2 R _ _ hphase (hLow k)); lra.
      -- rewrite invrK [c k + arc y]addrC.
         have hCycle := @real_sine_natural_period_shift R (arc y) (K k).
         have hLevel := @real_arcsine_sine R sine (@RealTrigonometry.cosine R)
           arc p (@RealTrigonometry.laws R) y hym hy1.
         exact: (eq_trans hCycle hLevel).
Qed.
End Cycles.
