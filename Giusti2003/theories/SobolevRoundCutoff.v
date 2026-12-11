(** Giusti (2003), section 3.4, Theorem 3.10. On concentric
    balls the cutoff in the proof is a single smooth function
    supported within the intermediate ball, where inward
    regularisation has a fixed positive margin. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanLebesgueHaar InnerNorm InnerNormInequalities InnerMetric InnerNormedTopology FiniteCoordinates
  EuclideanCoordinateMetric HilbertFormCompactness Hom NormClassOneUP MeasureUP.
From GT2001 Require Import SobolevClassicalGradient LocalMollification.
From Giusti2003 Require Import BoundaryRoundPatchCutoff BoundaryRoundPatchMeasure.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevRoundCutoff.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation e := (@coordinate_basis R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation B t := [set x : E | NX x < t].
Local Notation grad := (@gt_classical_gradient R m).

Lemma giusti_3_10_round_ball_margin rho r : rho < r ->
  let d := (r-rho) / 2 in
  0 < d /\ B rho `<=` @gt_7_3_interior_domain R m (B r) d.
Proof.
move=> hr d.
have hd0 : 0 < r-rho by rewrite subr_gt0.
have hd : 0 < d by rewrite /d divr_gt0 ?ltr0n.
split=> // x hx.
exists (r-rho); split.
- rewrite /d ltr_pdivrMr ?ltr0n // -{1}[r-rho]mulr1 (ltr_pM2l hd0).
  by change (is_true ((1%:R : R) < 2%:R)); rewrite ltr_nat.
move=> y hy.
change (is_true (NX y < r)).
have eY : y=(y-x)+x by rewrite subrK.
have hY := inner_norm_triangle hX (y-x) x.
rewrite -eY in hY.
apply: le_lt_trans (le_trans hY (lerD hy (lexx (NX x)))) _.
have hb : r-rho+NX x < r-rho+rho by rewrite ltrD2l.
by rewrite subrK in hb.
Qed.

Theorem giusti_3_10_round_cutoff rho s : rho < s ->
  exists (eta : X -> R^o) (J : X -> Hom X R^o) (K : set E) (b : R),
    is_norm_class_one_field NX NS setT eta J /\
    compact K /\ K `<=` B s /\
    (forall x, B rho x -> eta x = 1 /\ J x=0) /\
    (forall x, `|eta x| <= 1) /\ (forall x, ~ K x -> eta x=0 /\ J x=0) /\
    0 <= b /\ (forall x, NX (grad J x) <= b) /\
    (forall x y, K x -> K y -> NX (x-y) <= 2*s).
Proof.
move=> hs.
have [eta [J [K [b [_ [hEta [hK [_ [hKS [hIn [hEtaB [hOff [hb hJB]]]]]]]]]]]]] :=
  @giusti_10_3_round_patch_cutoff R m rho s hs.
exists eta,J,K,(m%:R*b); split=> //; split=> //; split=> //.
split; first by move=> x hx; exact: hIn x (ltW hx).
split=> //; split=> //; split; first by rewrite mulr_ge0 ?ler0n.
split.
- move=> x.
  have h := @euclidean_norm_coordinate_sum R m (grad J x).
  rewrite inner_norm_topologyE in h.
  apply: le_trans h _.
  have eS : (\sum_(i : 'I_m) b)=m%:R*b by rewrite sumr_const card_ord mulr_natl.
  rewrite -eS.
  by apply: ler_sum=> i _; rewrite /gt_classical_gradient ffunE;
    move: (hJB x (e i)); rewrite euclidean_coordinate_unit_norm mulr1.
move=> x y hx hy.
have h := inner_norm_triangle hX x (-y).
rewrite inner_normN in h.
apply: le_trans h _.
have eS : 2*s=s+s by ring.
rewrite eS; exact: lerD (ltW (@hKS x hx)) (ltW (@hKS y hy)).
Qed.
End SobolevRoundCutoff.
