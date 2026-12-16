(** Isakov (1987), proof of Theorem 1, pp. 282–283 of the
    English translation. Translate by the first centre and scale
    by the distance between the centres before applying Lemma 1. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  CoveringFamilyUP EuclideanCoordinateMetric UnitSphereSpace EuclideanLebesgueDimensions
  EuclideanLebesgueDeterminant EuclideanLebesgueTranslation EuclideanLinearMaps
  MeasureUP MeasureBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoCentreNormalisation.
Variables (R : realType) (n : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation ball := (@metric_open_ball R X).
Local Notation L := (@euclidean_lebesgue_measure R n).
Variables x y : X.
Local Notation d := (N (y-x)).
Local Notation lens := (ball x d `&` ball y d).

Definition isakov_1_normalise (z : X) : X := d^-1 *: (z-x).
Local Notation f := isakov_1_normalise.
Local Notation unit_lens := (ball (0:X) 1 `&` ball (f y) 1).

Theorem isakov_1_normalise_good_lens (S : set X) gamma : 0 < d ->
  (L (lens `\` S) <= gamma%:E * L lens)%E ->
  @euclidean_unit_sphere_set R n (f y) /\
  (L (unit_lens `\` (f @` S)) <= gamma%:E * L unit_lens)%E.
Proof.
move=> d0 exceptional.
have d_nonzero : d != 0 := lt0r_neq0 d0.
have unit_norm : N (f y) = 1.
  by rewrite /f inner_normZ ger0_norm ?invr_ge0 ?ltW // mulVf.
have recover z : x+d *: f z = z.
  by rewrite /f scalerA mulfV // scale1r addrC subrK.
have onto z : f (x+d *: z) = z.
  by rewrite /f addrAC subrr add0r scalerA mulVf // scale1r.
have inj : injective f by move=> a b same; rewrite -(recover a) -(recover b) same.
have distance a z : mdist (f a) (f z) = d^-1*mdist a z.
  rewrite !inner_metric_distanceE /f -scalerBr opprB addrA subrK.
  by rewrite inner_normZ ger0_norm ?invr_ge0 ?ltW.
have f_x : f x = 0 by rewrite /f subrr scaler0.
have image_lens : f @` lens = unit_lens.
  have local a z : ball a d z <-> ball (f a) 1 (f z).
    change (mdist a z < d <-> mdist (f a) (f z) < 1).
    by rewrite distance mulrC ltr_pdivrMr // mul1r.
  apply/seteqP; split=> z.
  - move=> [w [xw yw] <-]; rewrite -f_x.
    by split; [exact: (local x w).1 xw|exact: (local y w).1 yw].
  - move=> [xz yz].
    have xz' : ball (f x) 1 z by rewrite f_x.
    exists (x+d *: z); last exact: onto z.
    by split; [apply: (local x _).2|apply: (local y _).2]; rewrite onto.
have scale_mass A : L (f @` A) = (((d^-1)^+n)%:E * L A)%E.
  pose D := euclidean_diagonal_map (fun _ : 'I_n => d^-1).
  have D_eval z : (D : X -> X) z = d^-1 *: z.
    by apply/ffunP=> i; rewrite /D /= /euclidean_diagonal !ffunE.
  have det : euclidean_det D = (d^-1)^+n by rewrite /D euclidean_diagonal_det prodr_const card_ord.
  have -> : f @` A = D @` [set -x+z | z in A].
    apply/seteqP; split=> z.
    - move=> [w Aw <-]; exists (-x+w); first by exists w.
      by rewrite D_eval /f [(-x+w)]addrC.
    - move=> [w [u Au <-] <-]; exists u=> //.
      by rewrite D_eval /f [(-x+u)]addrC.
  by rewrite euclidean_lebesgue_linear_image det ger0_norm ?exprn_ge0 ?invr_ge0 ?ltW //
    euclidean_lebesgue_translation.
have image_difference : f @` (lens `\` S) = unit_lens `\` (f @` S).
  rewrite -image_lens; apply/seteqP; split=> z.
  - move=> [w [inside outside] <-]; split; first by exists w.
    by move=> [u Su same]; apply: outside; rewrite -(inj u w same).
  - move=> [[w inside equal] outside]; exists w=> //; split=> //.
    by move=> Sw; apply: outside; exists w.
split.
- exact: unit_norm.
- rewrite -image_difference -image_lens !scale_mass.
  rewrite muleA [(gamma%:E * ((d^-1)^+n)%:E)%E]muleC -muleA.
  apply: lee_wpmul2l; first by rewrite lee_fin exprn_ge0 ?invr_ge0 ?ltW.
  exact: exceptional.
Qed.

End TwoCentreNormalisation.
