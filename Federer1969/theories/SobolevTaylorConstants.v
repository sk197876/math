(** Federer (1969), 5.2.4, pp. 537–538, the coefficient of
    each differential in the ball estimate and the last integration
    factor. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
From Federer Require Import EuclideanBallVolume RealPower RealPowerSuccessor
  RealPowerHalfNatural RealPowerNaturalHausdorff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [sobolev_taylor_coefficient]: Federer 5.2.4, p. 537,
    the displayed factor before the L2 norm of the i-th differential,
    with the common factor 2N taken outside. *)
Definition sobolev_taylor_coefficient (R : realType) m i (r : R) :=
  (Num.sqrt ((i`!)%:R * euclidean_unit_ball_volume R m))^-1 *
    real_power r (i%:R - m%:R / 2).

(** Source for [sobolev_taylor_coefficient_volume]: supporting identity
    for the integrated Taylor bound in Federer 5.2.4, p. 538.
    Multiplying the coefficient by the volume of the ball yields
    its square root times the radius power divided by the
    square root of the factorial. *)
Lemma sobolev_taylor_coefficient_volume (R : realType) m i (r : R) :
  0 < r ->
  (euclidean_unit_ball_volume R m * r^+m) *
    sobolev_taylor_coefficient m i r =
  Num.sqrt (euclidean_unit_ball_volume R m * r^+m) *
    (r^+i / Num.sqrt ((i`!)%:R : R)).
Proof.
move=> hr.
pose a := euclidean_unit_ball_volume R m.
have ha : 0 < a := (euclidean_unit_ball_volumeE R m).2.
have hf : 0 < ((i`!)%:R : R) by rewrite ltr0n fact_gt0.
have hPower :
    real_power r (i%:R - m%:R / 2) =
      r^+i / Num.sqrt (r^+m).
  have hHalf := @real_power_half_natural R r m hr.
  have hNatural := @real_power_natural_exponent R r i (ltW hr).
  have hPos : 0 < Num.sqrt (r^+m) by rewrite sqrtr_gt0 exprn_gt0.
  have hRootPow : Num.sqrt (r^+m) = (Num.sqrt r)^+m.
    have hSq : ((Num.sqrt r)^+m)^+2 = r^+m by rewrite exprAC sqr_sqrtr ?ltW.
    by rewrite -{1}hSq sqrtr_sqr ger0_norm ?exprn_ge0 ?sqrtr_ge0.
  symmetry; apply: (mulfI (lt0r_neq0 hPos)).
  have hCancel : Num.sqrt (r^+m) * (r^+i / Num.sqrt (r^+m)) = r^+i.
    have -> : Num.sqrt (r^+m) * (r^+i / Num.sqrt (r^+m)) =
        r^+i * (Num.sqrt (r^+m) * (Num.sqrt (r^+m))^-1) by ring.
    by rewrite mulfV ?gt_eqF // mulr1.
  rewrite hCancel [Num.sqrt (r^+m) * _]mulrC hRootPow -hHalf
    -real_power_add_exponents_positive //.
  have -> : i%:R - m%:R / 2 + m%:R / 2 = (i%:R : R) by ring.
  exact: esym hNatural.
rewrite /sobolev_taylor_coefficient -/a hPower
  (@sqrtrM R _ _ (ltW hf)) (@sqrtrM R _ _ (ltW ha)) invfM.
pose A := Num.sqrt a.
pose B := Num.sqrt (r^+m).
pose C := Num.sqrt ((i`!)%:R : R).
have haNe : A != 0 by rewrite /A gt_eqF // sqrtr_gt0.
have hbNe : B != 0 by rewrite /B gt_eqF // sqrtr_gt0 exprn_gt0.
have hVolume : a * r^+m = (A*B)*(A*B).
  by rewrite -expr2 exprMn /A /B !sqr_sqrtr ?exprn_ge0 ?ltW.
change (a*r^+m * ((C^-1*A^-1)*(r^+i*B^-1)) =
  A*B*(r^+i*C^-1)).
rewrite hVolume.
have -> : A*B*(A*B)*((C^-1*A^-1)*(r^+i*B^-1)) =
    (A*(A*A^-1))*(B*(B*B^-1))*(r^+i*C^-1) by ring.
by rewrite !mulfV // !mulr1.
Qed.

(** Source for [sobolev_taylor_remainder_factor]: Federer 5.2.4,
    p. 538, last display and the bound (2N-m\geq1) immediately below.
    The integral factor (N/(N-m/2)) is at most (2N). *)
Lemma sobolev_taylor_remainder_factor (R : realType) m N :
  (m < N + N)%N -> (N%:R / (N%:R - m%:R / 2) <= 2 * N%:R :> R).
Proof.
move=> hm.
have hN : (0 < N)%N.
  by case: N hm=> //; rewrite addn0 ltn0.
have h1 : (m.+1%:R <= N%:R + N%:R :> R).
  by rewrite -natrD ler_nat.
have hTwo : 0 < (2 : R) by rewrite ltr0n.
have hGap : (1 / 2 <= N%:R - m%:R / 2 :> R).
  rewrite ler_pdivrMr // mulrBl divfK ?pnatr_eq0 //.
  rewrite -addn1 natrD in h1; lra.
have hPos : (0 < N%:R - m%:R / 2 :> R).
  apply: lt_le_trans hGap; by rewrite div1r invr_gt0 ltr0n.
have hInv : (N%:R - m%:R / 2)^-1 <= (2 : R).
  rewrite -[leLHS]mul1r ler_pdivrMr //.
  move: hGap; by rewrite ler_pdivrMr // [(N%:R - _) * 2]mulrC.
have hN0 : (0 <= N%:R :> R) by rewrite ler0n.
have hProd := ler_wpM2r hN0 hInv.
by move: hProd; rewrite [(N%:R - m%:R/2)^-1 * N%:R]mulrC.
Qed.

(** Source for [sobolev_taylor_coefficient_nonnegative]: supporting
    positivity of each coefficient on the right of the Sobolev
    bound in Federer 5.2.4, p. 537. *)
Lemma sobolev_taylor_coefficient_nonnegative (R : realType) m i (r : R) :
  0 <= sobolev_taylor_coefficient m i r.
Proof.
rewrite /sobolev_taylor_coefficient.
apply: mulr_ge0; last exact: real_power_nonnegative.
by rewrite invr_ge0 sqrtr_ge0.
Qed.

(** Source for [sobolev_taylor_bound_from_integrated_estimates]:
    the final arithmetic in Federer 5.2.4, pp. 537–538. After
    division by the ball volume, the terms below order N have
    factor one and the last has factor N/(N-m/2). The common
    printed factor 2N bounds both. *)
Lemma sobolev_taylor_bound_from_integrated_estimates (R : realType)
    m k (r v : R) (L : nat -> R) :
  0 < r ->
  (m < k.+1 + k.+1)%N ->
  (forall i, 0 <= L i) ->
  (euclidean_unit_ball_volume R m * r^+m) * v <=
    (\sum_(i < k.+1)
      ((Num.sqrt (euclidean_unit_ball_volume R m * r^+m) *
        (r^+i / Num.sqrt ((i`!)%:R : R))) * L i)) +
    (k.+1%:R / (k.+1%:R - m%:R / 2)) *
      ((Num.sqrt (euclidean_unit_ball_volume R m * r^+m) *
        (r^+k.+1 / Num.sqrt ((k.+1`!)%:R : R))) * L k.+1) ->
  v <= \sum_(i < k.+2) (2 * k.+1%:R) * sobolev_taylor_coefficient m i r * L i.
Proof.
move=> hr hm hL hI.
pose M := euclidean_unit_ball_volume R m * r^+m.
pose c := 2 * (k.+1%:R : R).
pose w i := sobolev_taylor_coefficient m i r * L i.
have hM : 0 < M := mulr_gt0 (euclidean_unit_ball_volumeE R m).2 (exprn_gt0 m hr).
have hw i : 0 <= w i :=
  mulr_ge0 (sobolev_taylor_coefficient_nonnegative m i r) (hL i).
have hRewrite i :
    (Num.sqrt M * (r^+i / Num.sqrt ((i`!)%:R : R))) * L i = M * w i.
  rewrite -(@sobolev_taylor_coefficient_volume R m i r hr) -/M /w.
  ring.
change (is_true (M * v <=
  (\sum_(i < k.+1) (Num.sqrt M * (r^+i / Num.sqrt ((i`!)%:R : R))) * L i) +
  (k.+1%:R / (k.+1%:R - m%:R / 2)) *
    ((Num.sqrt M * (r^+k.+1 / Num.sqrt ((k.+1`!)%:R : R))) * L k.+1))) in hI.
have hSum : (\sum_(i < k.+1) (Num.sqrt M * (r^+i / Num.sqrt ((i`!)%:R : R))) * L i) =
    M * (\sum_(i < k.+1) w i).
  rewrite mulr_sumr; apply: eq_bigr=> i _; exact: hRewrite.
rewrite hSum hRewrite mulrCA -mulrDr ler_pM2l // in hI.
apply: le_trans hI _.
have hc : 1 <= c.
  rewrite /c -natrM ler1n.
  by rewrite muln_gt0.
have hLow : 0 <= \sum_(i < k.+1) w i.
  by apply: sumr_ge0=> i _; exact: hw.
have hHead := ler_wpM2r hLow hc.
have hLast := ler_wpM2r (hw k.+1) (@sobolev_taylor_remainder_factor R m k.+1 hm).
have h := lerD hHead hLast.
rewrite mul1r mulr_sumr in h.
have hNormalized :
    (\sum_(i < k.+2) (2*k.+1%:R) * sobolev_taylor_coefficient m i r * L i) =
      \sum_(i < k.+2) c * w i.
  apply: eq_bigr=> i _; rewrite /c /w; ring.
rewrite hNormalized [leRHS]big_ord_recr /=.
exact h.
Qed.
