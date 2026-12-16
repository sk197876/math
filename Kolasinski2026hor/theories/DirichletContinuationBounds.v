(** MK2, Lemma 6.11, pp. 18–19, (2)–(5). Use the three
    estimates to control the inverses along the whole unit
    interval, starting from the signed Laplace equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology normed_module num_normedtype.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  NormDifferentialUP CompleteMetricUP.
From MK2 Require Import DirichletContinuity.
From MK2 Require Import DirichletBanachPath.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletContinuationBounds.
Variables (R : realType) (X Y : lmodType R) (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY)
  (hComplete : is_complete_metric_space (real_norm_metric_space hNX)).
Variables (L P : Hom X Y) (Z0 Z1 Z2 : X -> R).
Local Notation S t := (L+t*:P).
Local Notation I := [set t : real_line_metric R | 0 <= t <= 1].

Theorem mk2_6_11_dirichlet_continuation_from_estimates (D1 D2 D3 eps Lam B : R) :
  0 <= D1 -> 0 <= D2 -> 0 <= D3 -> 0 <= eps -> 0 <= Lam -> 0 <= B ->
  D1*D2*eps <= 1/2 ->
  (forall z, 0 <= Z0 z /\ 0 <= Z1 z /\ 0 <= Z2 z /\ NX z=Z0 z+Z1 z+Z2 z) ->
  (forall f, exists z, L z=f) ->
  (forall z, NY (L z) <= B*NX z) ->
  (forall z, NX z <= D1*NY (L z)) ->
  (forall t z, 0 <= t <= 1 -> NY (L z-S t z) <= D2*(eps*Z2 z+Lam*Z1 z)) ->
  (forall t z, 0 <= t <= 1 -> Z1 z <= D3*NY (S t z)) ->
  forall t, 0 <= t <= 1 ->
    exists V : Hom Y X, cancel V (S t) /\ cancel (S t) V /\
      forall f, NX (V f) <= 2*D1*(1+D2*D3*Lam)*NY f.
Proof.
move=> h1 h2 h3 he hLa hB hSmall hZ hOnto hBound hLap hPert hGrad.
have hI (t : real_line_metric R) : I t = (0 <= t <= 1) by [].
have hInjective : injective L.
  move=> x y hXY; apply: subr0_eq.
  apply: hNX.2; apply/eqP; rewrite eq_le (real_seminorm_nonnegative hNX.1) andbT.
  have h := hLap (x-y).
  by move: h; rewrite linearB /= hXY subrr (real_seminorm_zero hNY.1) mulr0.
have [J hJ] := choice hOnto.
have hJL : cancel J L := hJ.
have hLJ : cancel L J by move=> z; apply: hInjective; rewrite hJL.
have hJlin : linear J.
  move=> c x y; apply: hInjective.
  by rewrite hJL linearP /= !hJL.
pose J0 := @HomMap R Y X J (introT (asboolP _) hJlin).
have hJB : norm_bounded_linear NY NX J0.
  exists D1; split=> // f.
  change (NX (J f) <= D1*NY f).
  by move: (hLap (J f)); rewrite hJL.
have hPB : norm_bounded_linear NX NY P.
  exists (D2*(eps+Lam)); split; first by rewrite mulr_ge0 ?addr_ge0.
  move=> z.
  have [h0 [hG [hH eZ]]] := hZ z.
  have hG0 : Z1 z <= NX z by rewrite eZ (addrC (Z0 z)) -addrA lerDl addr_ge0.
  have hH0 : Z2 z <= NX z by rewrite eZ addrC lerDl addr_ge0.
  have h := hPert 1 z ltac:(by rewrite ler01 lexx).
  rewrite scale1r hom_addE opprD addrA subrr add0r (real_seminorm_negate hNY.1) in h.
  rewrite -mulrA mulrDl.
  exact: le_trans h (ler_wpM2l h2 (lerD (ler_wpM2l he hH0) (ler_wpM2l hLa hG0))).
have hUniform t z : I t -> NX z <= 2*D1*(1+D2*D3*Lam)*NY (S t z).
  move=> ht; move: ht; rewrite hI=> ht.
  have [h0 [hG [hH eZ]]] := hZ z.
  rewrite eZ.
  apply: (@mk2_6_11_second_derivative_absorption R _ _ _ _ eps Lam D1 D2 D3 h0 hG hH he hLa h1 h2 hSmall);
    last exact: hGrad z ht.
  rewrite -eZ.
  apply: le_trans (hLap z) _.
  apply: (@ler_wpM2l R _ h1).
  have hTriangle := @real_seminorm_triangle R Y NY hNY.1 (S t z) (L z-S t z).
  rewrite addrCA subrr addr0 in hTriangle.
  exact: le_trans hTriangle (lerD (lexx (NY (S t z))) (@hPert t z ht)).
have hConn : connected I.
  apply/(proj2 (connected_intervalP _))=> x y hx hy z /andP[hxz hzy].
  move: hx hy; rewrite !hI => /andP[hx _] /andP[_ hy].
  change (0 <= z <= 1).
  by rewrite (le_trans hx hxz) (le_trans hzy hy).
have hC : 0 <= 2*D1*(1+D2*D3*Lam).
  have hD : 0 <= D2*D3*Lam := mulr_ge0 (mulr_ge0 h2 h3) hLa.
  exact: (mulr_ge0 (mulr_ge0 (ler0n R 2) h1) (addr_ge0 ler01 hD)).
have hClosed : closed I.
  have eI : I = [set t : real_line_metric R | 0 <= t] `&` [set t : real_line_metric R | t <= 1].
    apply/seteqP; split=> t /=; first by move/andP.
    by move=> [hlo hhi]; apply/andP.
  rewrite eI; apply: closedI; [exact: closed_ge|exact: closed_le].
move=> t ht.
exact: (@mk2_6_11_bounded_linear_dirichlet_path R X Y NX NY hNX hComplete L P J0 I _ B
  hClosed hConn ltac:(by rewrite hI lexx ler01) hC hB hLJ hJL hPB hJB hBound hUniform
  t ltac:(by rewrite hI)).
Qed.
End DirichletContinuationBounds.
