(** Federer (1969), 4.2.6, p. 403: "One readily verifies that ... sigma_m
    is locally Lipschitzian."  The estimate used: if 0 < w <= u_m(x),
    0 < w <= u_m(y) and |x - y| < 1, then
      |sigma_m(x) - sigma_m(y)| <= n^(1/2) (1/w + 1/w^2) |x - y|.
    The coordinates of sigma_m are the functions
    psi(t, w) = e(t) + clamp((t - e(t))/w), e(t) the nearest even
    integer; psi(., w) is (1/w)-Lipschitzian on intervals of length
    less than one, by the consistency of the definition at odd
    integers. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities RealNormUP NormMetric HilbertFormCompactness
  LipschitzUP
  EuclideanCoordinateMetric EuclideanCubeRadius
  CubicalSkeletonParity CubicalSkeleton CubicalRetractionOrder
  CubicalRetraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalCoordinateRetraction.
Variable R : realType.
Implicit Types (s t z w : R).

(** Supporting: the coordinate function psi(t, w) of sigma_m. *)
Definition cubical_coordinate_retraction t w : R :=
  cubical_even_round t + cubical_clamp ((t - cubical_even_round t) / w).

Local Notation psi := cubical_coordinate_retraction.

(** Supporting: the scalar form of the consistency remark, Federer
    4.2.6, p. 403. *)
Lemma cubical_coordinate_retraction_even t w z :
  cubical_even z -> `|t - z| <= 1 -> 0 < w <= 1 ->
  psi t w = z + cubical_clamp ((t - z) / w).
Proof.
move=> hz htz hw; rewrite /psi.
case: (cubical_even_round_close hz htz)=> [<-|[h1 h2]] //.
rewrite !cubical_clamp_unit //.
by rewrite addrC subrK [RHS]addrC subrK.
Qed.

Lemma cubical_coordinate_retraction_lipschitz t t' w :
  0 < w <= 1 -> `|t - t'| < 1 -> `|psi t w - psi t' w| <= `|t - t'| / w.
Proof.
move=> hw.
have [hw0 hw1] := andP hw.
wlog: t t' / t <= t' => [hwlog|htt'].
  case/orP: (le_total t t')=> h; first exact: hwlog.
  by rewrite [`|psi t w - _|]distrC [`|t - t'|]distrC; exact: hwlog.
move=> hlt.
have [b1 b2] := cubical_even_round_bounds t.
have hz := cubical_even_round_even t.
set z := cubical_even_round t in b1 b2 hz *.
have hzt : `|t - z| <= 1 by rewrite ler_norml; apply/andP; split; lra.
have hdiv a b : `|cubical_clamp (a / w) - cubical_clamp (b / w)| <=
    `|a - b| / w.
  apply: le_trans (cubical_clamp_lipschitz _ _) _.
  by rewrite -mulrBl normrM normfV (gtr0_norm hw0).
have hdist : 0 <= t' - t by lra.
have [hnear|hfar] := lerP (t' - z) 1.
- have hzt' : `|t' - z| <= 1 by rewrite ler_norml; apply/andP; split; lra.
  rewrite (cubical_coordinate_retraction_even hz hzt hw)
    (cubical_coordinate_retraction_even hz hzt' hw).
  rewrite opprD addrACA subrr add0r.
  have e : t - z - (t' - z) = t - t' by rewrite opprB addrA subrK.
  by have := hdiv (t - z) (t' - z); rewrite e.
- pose o := z + 1.
  have hz2 : cubical_even (z + 2).
    by case/cubical_evenP: hz=> k ->; apply/cubical_evenP; exists (k + 1);
      rewrite intrD; lra.
  have hzt2 : `|t' - (z + 2)| <= 1.
    have : `|t - t'| = t' - t by rewrite distrC ger0_norm.
    move=> e; rewrite e in hlt.
    by rewrite ler_norml; apply/andP; split; lra.
  have ho1 : `|o - z| <= 1.
    have -> : o - z = 1 by rewrite /o; lra.
    by rewrite normr1.
  have ho2 : `|o - (z + 2)| <= 1.
    have -> : o - (z + 2) = -1 by rewrite /o; lra.
    by rewrite normrN normr1.
  have hpo : psi o w = o.
    rewrite (cubical_coordinate_retraction_even hz ho1 hw).
    have -> : o - z = 1 by rewrite /o; lra.
    by rewrite cubical_clamp_unit ?normr1.
  have e1 := cubical_coordinate_retraction_even hz hzt hw.
  have e2 := cubical_coordinate_retraction_even hz2 hzt2 hw.
  have := ler_distD (psi o w) (psi t w) (psi t' w).
  rewrite hpo; set A := `|psi t w - o|; set B := `|o - psi t' w|.
  have hdz (zz a b : R) : `|zz + cubical_clamp (a / w) -
      (zz + cubical_clamp (b / w))| <= `|a - b| / w.
    by rewrite opprD addrACA subrr add0r; exact: hdiv.
  have hto : t <= o by rewrite /o; lra.
  have hot : o <= t' by rewrite /o; lra.
  have hA : A <= (o - t) / w.
    rewrite /A e1 -[X in `|_ - X|]hpo
      (cubical_coordinate_retraction_even hz ho1 hw).
    apply: le_trans (hdz _ _ _) _.
    have -> : t - z - (o - z) = - (o - t) by lra.
    by rewrite normrN ger0_norm // subr_ge0.
  have hB : B <= (t' - o) / w.
    rewrite /B -[X in `|X - _|]hpo e2
      (cubical_coordinate_retraction_even hz2 ho2 hw).
    apply: le_trans (hdz _ _ _) _.
    have -> : o - (z + 2) - (t' - (z + 2)) = - (t' - o) by lra.
    by rewrite normrN ger0_norm // subr_ge0.
  have -> : `|t - t'| / w = (o - t) / w + (t' - o) / w.
    rewrite -mulrDl distrC ger0_norm //; congr (_ / _); lra.
  lra.
Qed.

Lemma cubical_coordinate_retraction_weight t w w' :
  0 < w -> 0 < w' ->
  `|psi t w - psi t w'| <= `|w - w'| / (w * w').
Proof.
move=> hw hw'; rewrite /psi opprD addrACA subrr add0r.
apply: le_trans (cubical_clamp_lipschitz _ _) _.
set s := t - cubical_even_round t.
have hs : `|s| <= 1.
  have [h1 h2] := cubical_even_round_bounds t.
  by rewrite ler_norml; apply/andP; split; rewrite /s; lra.
have -> : s / w - s / w' = s * ((w' - w) / (w * w')).
  by field; rewrite ?gt_eqF.
rewrite !normrM normfV [`|w' - w|]distrC (gtr0_norm (mulr_gt0 hw hw')).
rewrite -[X in _ <= X]mul1r; apply: ler_pM=> //.
by rewrite divr_ge0 // ltW // mulr_gt0.
Qed.

End CubicalCoordinateRetraction.

Section CubicalRetractionLipschitz.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n).
Implicit Types (x y : X) (m : nat).

(** Supporting: the quantitative Lipschitz estimate for sigma_m. *)
Lemma cubical_retraction_lipschitz_estimate m x y w :
  0 < w -> w <= u m x -> w <= u m y -> NX (x - y) < 1 ->
  NX (sigma m x - sigma m y) <=
    Num.sqrt n%:R * ((w^-1 + (w * w)^-1) * NX (x - y)).
Proof.
move=> hw hwx hwy hxy.
have hux : 0 < u m x := lt_le_trans hw hwx.
have huy : 0 < u m y := lt_le_trans hw hwy.
have [_ hux1] := andP (federer_4_2_6_weight_bounds m x).
have [_ huy1] := andP (federer_4_2_6_weight_bounds m y).
have hN := inner_norm_nonnegative (@euclidean_inner_productP R n) (x - y).
apply: euclidean_coordinate_cube_norm_bound=> [|i].
  by apply: mulr_ge0=> //; apply: addr_ge0; rewrite invr_ge0 ?mulr_ge0 ?ltW.
have hxi : `|x i - y i| <= NX (x - y).
  by have := euclidean_coordinate_norm_bound i (x - y); rewrite !ffunE.
rewrite !ffunE.
change (`|cubical_coordinate_retraction (x i) (u m x) -
  cubical_coordinate_retraction (y i) (u m y)| <=
  (w^-1 + (w * w)^-1) * NX (x - y)).
apply: le_trans (ler_distD (cubical_coordinate_retraction (y i) (u m x))
  _ _) _.
rewrite mulrDl; apply: lerD.
- have hw1 : 0 < u m x <= 1 by rewrite hux hux1.
  apply: le_trans (cubical_coordinate_retraction_lipschitz hw1
    (le_lt_trans hxi hxy)) _.
  rewrite mulrC; apply: ler_pM=> //; first by rewrite invr_ge0 ltW.
  by rewrite lef_pV2 ?posrE.
- apply: le_trans (cubical_coordinate_retraction_weight _ hux huy) _.
  rewrite mulrC; apply: ler_pM=> //.
  + by rewrite invr_ge0 ltW // mulr_gt0.
  + by rewrite lef_pV2 ?posrE ?mulr_gt0 // ler_pM // ltW.
  + exact: le_trans (federer_4_2_6_weight_lipschitz m x y) _.
Qed.

(** Source for [federer_4_2_6_retraction_locally_lipschitz]: sigma_m is
    locally Lipschitzian on R^n ~ W''_(n-m-1) = {x : u_m(x) > 0}
    ("One readily verifies"), Federer 4.2.6, p. 403. *)
Theorem federer_4_2_6_retraction_locally_lipschitz m :
  @is_locally_metric_lipschitz R XT XT [set x | 0 < u m x] (sigma m).
Proof.
move=> x0 hx0.
pose r := Num.min (u m x0 / 2) (1 / 2).
have hr : 0 < r by rewrite lt_min !divr_gt0.
exists (ball (x0 : XT) r); split; first exact: nbhsx_ballx.
pose w := u m x0 / 2.
have hw : 0 < w by rewrite divr_gt0.
pose M := Num.sqrt n%:R * (w^-1 + (w * w)^-1) + 1.
have hM : 0 < M.
  have hw' : 0 <= w := ltW hw.
  rewrite /M ltr_pwDr // mulr_ge0 ?sqrtr_ge0 //.
  by apply: addr_ge0; rewrite invr_ge0 // mulr_ge0.
exists M; split=> //; split; first exact: ltW.
have hball x : ball (x0 : XT) r x -> NX (x0 - x) < r.
  by rewrite ballEmdist /= real_norm_metric_distanceE.
have hweight x : ball (x0 : XT) r x -> w <= u m x.
  move=> /hball hx.
  have := federer_4_2_6_weight_lipschitz m x0 x.
  have : r <= u m x0 / 2 by rewrite /r ge_min lexx.
  rewrite /w ler_norml=> hr2 /andP [h1 h2]; lra.
move=> x y [_ hx] [_ hy]; rewrite !real_norm_metric_distanceE.
have hxy : NX (x - y) < 1.
  have hx' := hball x hx; have hy' := hball y hy.
  have := inner_norm_triangle (@euclidean_inner_productP R n) (x - x0)
    (x0 - y).
  rewrite addrA subrK.
  rewrite -[NX (x - x0)](inner_normN (@euclidean_inner_productP R n)) opprB.
  have : r <= 1 / 2 by rewrite /r ge_min lexx orbT.
  lra.
apply: le_trans (cubical_retraction_lipschitz_estimate hw (hweight x hx)
  (hweight y hy) hxy) _.
rewrite mulrA; apply: ler_wpM2r; first exact: inner_norm_nonnegative.
by rewrite /M lerDl.
Qed.

End CubicalRetractionLipschitz.
