(** Isakov (1987), proof of Theorem 1, pp. 282–283 of the
    English translation. The intersection of the two comparison
    balls contains the half-radius ball at their midpoint.
    Add the exceptional masses at the two centres. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormedTopology CoveringFamilyUP EuclideanBallVolume EuclideanLebesgueDimensions
  MeasureUP MeasureBasic StieltjesContinuityPoints.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoCentreGoodLens.
Variables (R : realType) (n : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation ball := (@metric_open_ball R X).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Variables x y : X.
Local Notation d := (N (y-x)).
Local Notation lens := (ball x d `&` ball y d).

Lemma isakov_1_two_centre_lens_mass : 0 < d ->
  (L (ball x d) <= ((2:R)^+n)%:E * L lens)%E.
Proof.
move=> d0.
pose c : X := x+(2:R)^-1 *: (y-x).
have half0 : 0 <= (2:R)^-1 by rewrite invr_ge0 ler0n.
have xc : mdist x c = d/2.
  rewrite inner_metric_distanceE /c opprD addrA subrr add0r inner_normN inner_normZ.
  by rewrite ger0_norm // mulrC.
have yc : mdist y c = d/2.
  rewrite inner_metric_distanceE /c opprD addrA.
  have half : (1-(2:R)^-1) = (2:R)^-1.
    have twice : (2:R)^-1*2 = 1 by rewrite mulVf ?pnatr_eq0.
    rewrite mulr_natr mulr2n in twice; lra.
  by rewrite -{1}(scale1r (y-x)) -scalerBl half inner_normZ ger0_norm // mulrC.
have inside : ball c (d/2) `<=` lens.
  move=> z near; split.
  - change (is_true (mdist x z < d)); have triangle := metric_triangle x c z.
    rewrite xc in triangle; change (is_true (mdist c z < d/2)) in near; lra.
  - change (is_true (mdist y z < d)); have triangle := metric_triangle y c z.
    rewrite yc in triangle; change (is_true (mdist c z < d/2)) in near; lra.
have volume a r : 0 < r -> L (ball a r) = (omega*r^+n)%:E.
  move=> r0.
  have -> : ball a r = [set z : X | `|z-a| < r].
    by apply/seteqP; split=> z; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE inner_norm_topologyE.
  by rewrite euclidean_ball_measure.
have hhalf : 0 < d/2 by rewrite divr_gt0 ?ltr0n.
apply: (@le_trans _ _ (((2:R)^+n)%:E * L (ball c (d/2)))%E _); last first.
  apply: lee_wpmul2l; first by rewrite lee_fin exprn_ge0 ?ler0n.
  exact: (@measure_mono R X L (@euclidean_lebesgue_is_measure R n) _ _ inside).
rewrite (volume x d d0) (volume c (d/2) hhalf) -EFinM lee_fin.
have factor : (2:R)^+n*((2:R)^-1)^+n = 1.
  by rewrite -exprMn mulfV ?pnatr_eq0 // expr1n.
have mass : (2:R)^+n * (omega * (d/2)^+n) = omega*d^+n.
  rewrite exprMn.
  have -> : (2:R)^+n * (omega * (d^+n*((2:R)^-1)^+n)) =
    ((2:R)^+n*((2:R)^-1)^+n)*(omega*d^+n) by ring.
  by rewrite factor mul1r.
by rewrite mass.
Qed.

Theorem isakov_1_two_centre_good_lens (E1 E2 : set X) eta :
  0 < d -> 0 <= eta ->
  (L E1 <= eta%:E * L (ball x d))%E -> (L E2 <= eta%:E * L (ball y d))%E ->
  (L (lens `\` (lens `\` (E1 `|` E2))) <=
    (2*eta*(2:R)^+n)%:E * L lens)%E.
Proof.
move=> d0 eta0 bad1 bad2.
have equal : L (ball y d) = L (ball x d).
  have volume a : L (ball a d) = (omega*d^+n)%:E.
    have -> : ball a d = [set z : X | `|z-a| < d].
      by apply/seteqP; split=> z; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE inner_norm_topologyE.
    by rewrite euclidean_ball_measure.
  by rewrite !volume.
have inside : lens `\` (lens `\` (E1 `|` E2)) `<=` E1 `|` E2.
  move=> z [in_lens outside]; apply: contrapT=> off.
  exact: outside (conj in_lens off).
have measure_L := @euclidean_lebesgue_is_measure R n.
apply: le_trans (measure_mono measure_L inside) _.
apply: le_trans (@measure_union_le R X L E1 E2 measure_L) _.
have upper := leeD bad1 bad2.
have finite_ball : L (ball x d) = (omega*d^+n)%:E.
  have -> : ball x d = [set z : X | `|z-x| < d].
    by apply/seteqP; split=> z; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE inner_norm_topologyE.
  by rewrite euclidean_ball_measure.
rewrite equal finite_ball -!EFinM -EFinD in upper.
have twice : eta*(omega*d^+n)+eta*(omega*d^+n) = (2*eta)*(omega*d^+n) by ring.
rewrite twice EFinM -finite_ball in upper.
apply: le_trans upper _.
rewrite [((2*eta*(2:R)^+n)%:E)]EFinM -muleA.
apply: lee_wpmul2l; first by rewrite lee_fin mulr_ge0 ?ler0n.
exact: isakov_1_two_centre_lens_mass d0.
Qed.

End TwoCentreGoodLens.
