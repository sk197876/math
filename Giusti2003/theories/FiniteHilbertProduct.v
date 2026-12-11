(** Giusti (2003), Theorem 10.15, pp. 368–369. The finite
    coordinate product used for the square-integrable gradients. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import Bilinear InnerProductUP InnerProductLaws
  InnerNorm InnerMetric InnerNormedTopology HilbertSpaceUP MetricSequentialCompleteness
  MetricCauchyImages.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteHilbertProduct.
Variables (R : realType) (V : lmodType R) (I : finType).
Variables (B : V -> V -> R) (hB : is_inner_product B).
Local Notation W := [the lmodType R of {ffun I -> V}].
Local Notation N := (inner_norm hB).

Definition giusti_product_pairing (u v : W) : R :=
  \sum_i B (u i) (v i).

Lemma giusti_product_inner_product : is_inner_product giusti_product_pairing.
Proof.
have hLin w : linear (giusti_product_pairing^~ w : W -> R^o).
  move=> a x y.
  change (giusti_product_pairing (a *: x + y) w =
    a * giusti_product_pairing x w + giusti_product_pairing y w).
  rewrite /giusti_product_pairing.
  under eq_bigr do rewrite !ffunE (inner_bilinear hB).1.
  by rewrite big_split /= mulr_sumr.
have hSym u v : giusti_product_pairing u v = giusti_product_pairing v u.
  by apply: eq_bigr=> i _; rewrite (inner_symmetric hB (u i) (v i)).
constructor; last first.
- move=> u.
  have hnn : 0 <= giusti_product_pairing u u.
    rewrite /giusti_product_pairing.
    by apply: sumr_ge0=> i _; exact (inner_nonnegative hB (u i)).
  rewrite lt_neqAle hnn andbT.
  congr (~~ _); apply/eqP/eqP.
  + move=> he; apply/ffunP=> i; rewrite ffunE.
    apply/eqP; rewrite -(inner_self_eq0 hB).
    have hTerm := @psumr_eq0P R I predT (fun j => B (u j) (u j))
      (fun j _ => inner_nonnegative hB _) (esym he) i isT.
    by rewrite hTerm.
  + move=> ->; symmetry; apply: big1=> i _; by rewrite !ffunE (bil0l (inner_bilinear hB)).
- exact: hSym.
split; first exact: hLin.
move=> w a x y.
change (giusti_product_pairing w (a *: x + y) =
  a * giusti_product_pairing w x + giusti_product_pairing w y).
by rewrite ![giusti_product_pairing w _]hSym hLin.
Qed.

Local Notation hW := giusti_product_inner_product.
Local Notation NW := (inner_norm hW).
Lemma giusti_product_norm_square (u : W) :
  NW u ^+ 2 = \sum_i (N (u i))^+2.
Proof.
rewrite inner_norm_sqr /giusti_product_pairing.
by apply: eq_bigr=> i _; rewrite inner_norm_sqr.
Qed.

Lemma giusti_product_coordinate_norm (u : W) i : N (u i) <= NW u.
Proof.
rewrite -(ler_sqr (inner_norm_nonnegative hB _) (inner_norm_nonnegative hW _))
  giusti_product_norm_square (bigD1 i) //=.
rewrite lerDl; by apply: sumr_ge0=> j _; exact: sqr_ge0.
Qed.

Theorem giusti_product_hilbert : is_hilbert_space hB -> is_hilbert_space hW.
Proof.
move=> hV F hF hCF.
pose T := inner_metric_space hB.
pose U := inner_metric_space hW.
pose pr i (w : U) : T := w i.
have hSub (u v : W) i : (u-v) i = u i - v i by rewrite !ffunE.
have hProper i : ProperFilter (pr i @ F) := @fmap_proper_filter U T (pr i) F hF.
have hCauchy i : cauchy (pr i @ F).
  apply: (@distance_nonincreasing_cauchy_image R U T (pr i) F hF) => // u v.
  rewrite !inner_metric_distanceE.
  rewrite /pr -hSub; exact: giusti_product_coordinate_norm.
have hx i : exists x : T, pr i @ F --> x := proj1 (cvg_ex _)
  (hV (pr i @ F) (hProper i) (hCauchy i)).
have [x hLimit] := choice hx.
pose w : U := [ffun i => x i].
apply/cvg_ex; exists w.
apply: (proj2 (@fcvg_ballP R U F hF w))=> e he.
pose d : R := e / (1 + #|I|%:R).
have hDen : 0 < (1 + #|I|%:R : R).
  apply: lt_le_trans (ltr01 : (0 : R) < 1) _.
  by rewrite lerDl ler0n.
have hd : 0 < d by rewrite /d divr_gt0.
have hNear i : F [set z : U | mdist (x i) (pr i z) < d].
  have hi := @fcvg_ball R T (pr i @ F) (hProper i) (x i) (hLimit i) d hd.
  change (F [set z : U | @ball R T (x i) d (pr i z)]) in hi.
  apply: (@filterS U F hF _ _ _ hi)=> z.
  by rewrite ballEmdist.
have hBoth : F [set z : U | forall i, mdist (x i) (pr i z) < d].
  exact: (@filter_forall U I
    (fun i => [set z : U | mdist (x i) (pr i z) < d]) F hF hNear).
apply: (@filterS U F hF _ _ _ hBoth)=> z hz.
rewrite ballEmdist.
change (NW (w-z) < e).
rewrite -(ltr_sqr (inner_norm_nonnegative hW _) (ltW he)) giusti_product_norm_square.
have hEach i : (N ((w-z : W) i))^+2 <= d^+2.
  have hi := hz i.
  rewrite inner_metric_distanceE in hi.
  rewrite hSub /w ffunE /pr.
  exact: (lerXn2r 2%N (inner_norm_nonnegative hB _) (ltW hd) (ltW hi)).
have hS : (\sum_i (N ((w-z : W) i))^+2) <= \sum_(i : I) d^+2.
  by apply: ler_sum=> i _; exact: hEach.
apply: le_lt_trans hS _.
rewrite sumr_const cardT -mulr_natl.
have hdE : (1 + #|I|%:R) * d = e by rewrite /d mulrCA mulfV ?mulr1 // gt_eqF.
have hd2 : 0 < d^+2 := exprn_gt0 2 hd.
have hSquareE : e^+2 = (1 + #|I|%:R)^+2 * d^+2.
  have h := congr1 (fun t : R => t^+2) (esym hdE).
  change (e^+2 = ((1 + #|I|%:R) * d)^+2) in h.
  by rewrite exprMn in h.
rewrite -cardE.
rewrite hSquareE (ltr_pM2r hd2).
apply: lt_le_trans (_ : #|I|%:R < 1 + #|I|%:R) _; first by rewrite ltrDr.
have hOne : (1 : R) <= 1 + #|I|%:R by rewrite lerDl.
have h := @ler_wpM2r R (1 + #|I|%:R) (ltW hDen) 1 (1 + #|I|%:R) hOne.
by rewrite mul1r -expr2 in h.
Qed.
End FiniteHilbertProduct.
