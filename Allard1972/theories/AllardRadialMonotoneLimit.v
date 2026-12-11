(** Allard (1972), 5.1(2)–(3), pp. 445–446.
    A nonnegative monotone radial mass quotient has a finite
    limit at zero through all positive radii. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal lra.
From Federer Require Import ExtendedRealBounds ExtendedRealOrderTopology PositiveRadiusLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardRadialMonotoneLimit.
Variables (R : realType) (D : R) (g : R -> R).
Local Notation G := (fun t : R => (g t)%:E).

Theorem allard_radial_monotone_limit :
  0 < D -> (forall t, 0 < t -> t < D -> 0 <= g t) ->
  (forall r s, 0 < r -> r <= s -> s < D -> g r <= g s) ->
  exists a : R, [ /\ 0 <= a, positive_radius_upper_limit G = a%:E,
    positive_radius_lower_limit G = a%:E & forall t, 0 < t -> t < D -> a <= g t ].
Proof.
move=> D0 nonnegative monotone.
pose c := extended_real_inf (positive_radius_values G D).
have value t : 0 < t -> t < D -> positive_radius_values G D (G t).
  by move=> t0 tD; exists t; rewrite t0 tD.
have c0 : (0 <= c)%E.
  apply: extended_real_inf_greatest=> z [t [/andP [t0 tD] ->]].
  by rewrite lee_fin; exact: nonnegative t t0 tD.
have half_positive : 0 < D/2 by rewrite divr_gt0 ?ltr0n.
have half_less : D/2 < D by lra.
have cfinite : c \is a fin_num.
  rewrite (ge0_fin_numE c0).
  exact: le_lt_trans (extended_real_inf_lower (value (D/2) half_positive half_less)) (ltry (g (D/2))).
have lower : (c <= positive_radius_lower_limit G)%E := positive_radius_lower_ge_level G D0.
have upper : (positive_radius_upper_limit G <= c)%E.
  rewrite leNgt; apply/negP=> lt_c.
  have [t [t0 [tD small]]] :
      exists t : R, 0 < t /\ t < D /\ (G t < positive_radius_upper_limit G)%E.
    case: (pselect (exists t : R, 0 < t /\ t < D /\ (G t < positive_radius_upper_limit G)%E))=> // none.
    exfalso.
    have opposite : (positive_radius_upper_limit G <= c)%E.
      apply: extended_real_inf_greatest=> z [t [/andP [t0 tD] ->]].
      by rewrite leNgt; apply/negP=> lt_t; apply: none; exists t.
    by have h := lt_le_trans lt_c opposite; rewrite ltxx in h.
  have bound : (extended_real_sup (positive_radius_values G t) <= G t)%E.
    apply: extended_real_sup_least=> z [u [/andP [u0 ut] ->]].
    by rewrite lee_fin; exact: monotone u t u0 (ltW ut) tD.
  have h := le_trans (positive_radius_upper_le_level G t0) bound.
  by have h' := lt_le_trans small h; rewrite ltxx in h'.
have ordered := positive_radius_limits_ordered G.
have upper_value : positive_radius_upper_limit G = c.
  by apply/le_anti/andP; split; [exact upper | exact: le_trans lower ordered].
have lower_value : positive_radius_lower_limit G = c.
  by apply/le_anti/andP; split; [exact: le_trans ordered upper | exact lower].
exists (fine c); rewrite (fineK cfinite); split=> //.
- by move: c0; rewrite -(fineK cfinite) lee_fin.
- move=> t t0 tD.
  have h := extended_real_inf_lower (value t t0 tD).
  change (is_true (c <= G t)%E) in h.
  by rewrite -(fineK cfinite) lee_fin in h.
Qed.

End AllardRadialMonotoneLimit.
