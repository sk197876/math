(** Giusti (2003), §10.1 and Theorem 10.5, pp. 351–354.
    Choose one sequence of admissible positive difference steps
    for all scalar coordinates in the compact approximation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals constructive_ereal ereal.
From Federer Require Import ReciprocalSequenceLimits RealErrorOrderLimit ExtendedRealOrderLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Theorem giusti_10_5_small_positive_steps (R : realType) (r : R) : 0 < r ->
  exists steps : nat -> R,
    (forall j, 0 < steps j < r) /\
    forall epsilon : R, 0 < epsilon -> exists j0, forall j, (j0 <= j)%N -> 0 < `|steps j| < epsilon.
Proof.
move=> hr.
pose a := Order.min 1 (r/2).
have ha : 0 < a by rewrite /a lt_min ltr01 divr_gt0 ?ltr0n.
have ha1 : a <= 1 by rewrite /a ge_min lexx.
have har : a < r.
  rewrite /a gt_min.
  have he : r/2 < r.
    have h : r+r = r*2 by rewrite mulr_natr mulr2n.
    rewrite ltr_pdivrMr ?ltr0n // -h.
    by rewrite -{1}(addr0 r) ltrD2l.
  by rewrite he orbT.
pose h j := a/(j.+1%:R).
have hPos j : 0 < h j by rewrite /h divr_gt0 ?ltr0n.
have hInv j : (j.+1%:R : R)^-1 <= 1 by rewrite invf_le1 ?ltr0n // ler1n.
have hLe j : h j <= a.
  by move: (@ler_wpM2l R a (ltW ha) _ _ (hInv j)); rewrite mulr1.
have hLim : extended_order_limit (fun j => (h j)%:E) 0.
  apply: reciprocal_natural_error_limit=> j.
  rewrite (ger0_norm (ltW (hPos j))) /h.
  have hj : 0 <= (j.+1%:R : R)^-1 by rewrite invr_ge0 ler0n.
  by move: (@ler_wpM2r R _ hj _ _ ha1); rewrite mul1r.
exists h; split.
- move=> j; by rewrite hPos (le_lt_trans (hLe j) har).
move=> epsilon he.
have [j0 hj0] := @extended_finite_order_limit_error R h 0 _ hLim he.
exists j0=> j hj.
rewrite (ger0_norm (ltW (hPos j))) hPos.
by move: (hj0 j hj); rewrite subr0 (ger0_norm (ltW (hPos j))).
Qed.
