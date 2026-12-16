(** MK2, Remark 7.3. On each line through zero, the degree-zero
    and degree-one exterior powers give the constant and quadratic
    terms of the squared integrand, as in Federer 5.1.9, p. 528. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts EuclideanExteriorGramRank InnerProductLaws
  RealNormUP NormLittleOPower.
From MK2 Require Import AreaIntegrand AreaIntegrandSmooth AreaExteriorPowers.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section Radicand.
Variable R : realType.
Variables m n : nat.
Local Notation H := (Hom (R_n R m.+1) (R_n R n)).
Local Notation Phi := (@mk2_7_2_area_integrand R m.+1 n).
Local Notation b L := (euclidean_hom_inner_product L L).
Local Notation S L := (\sum_(i : 'I_m.+2) euclidean_exterior_gram (val i) L).

(** Source for [area_integrand_radicand_on_line]: MK2, Remark 7.3
    and Federer 5.1.9, p. 528. Higher exterior powers contribute at
    least four scalar powers. *)
Lemma area_integrand_radicand_on_line (L : H) (t : R) :
  S (t *: L) = 1 + t ^+ 2 * b L +
    t ^+ 4 * (\sum_(i : 'I_m) t ^+ (val i + val i) * euclidean_exterior_gram (val i).+2 L).
Proof.
rewrite !big_ord_recl /= area_exterior_gram_zero_degree
  area_exterior_gram_scale area_exterior_gram_first_degree.
rewrite addrA big_distrr.
congr (_ + _).
apply: eq_bigr=> i _.
change (euclidean_exterior_gram (val i).+2 (t *: L) =
  t ^+ 4 * (t ^+ (val i + val i) * euclidean_exterior_gram (val i).+2 L)).
by rewrite area_exterior_gram_scale mulrA -exprD !addSn !addnS.
Qed.

(** Source for [area_integrand_origin]: the value in MK2 Remark 7.3. *)
Lemma area_integrand_origin : Phi 0 = 1.
Proof.
have h := area_integrand_radicand_on_line (0 : H) 0.
rewrite scale0r !expr0n /= !mul0r !addr0 in h.
by rewrite /mk2_7_2_area_integrand h sqrtr1.
Qed.

(** Source for [area_integrand_quadratic_line_remainder]: the divided
    directional coefficients in MK2 Remark 7.3 follow by expanding
    the positive square root of the squared exterior sum. *)
Theorem area_integrand_quadratic_line_remainder (L : H) :
  @norm_little_o_power R R^o (fun t => `|t|)
    (fun t => Phi (t *: L) - (1 + t ^+ 2 * (b L / 2))) 2.
Proof.
pose E t := \sum_(i : 'I_m) t ^+ (val i + val i) * euclidean_exterior_gram (val i).+2 L.
pose C := \sum_(i : 'I_m) euclidean_exterior_gram (val i).+2 L.
have hC : 0 <= C by apply: sumr_ge0=> i _; exact: euclidean_exterior_gram_nonnegative.
have hb : 0 <= b L := inner_nonnegative (@euclidean_hom_inner_productP R m.+1 n) L.
have hE t : `|t| <= 1 -> `|E t| <= C.
  move=> ht.
  apply: le_trans (ler_norm_sum _ _ _) _.
  apply: ler_sum=> i _.
  rewrite normrM normrX (ger0_norm (euclidean_exterior_gram_nonnegative _ _)).
  rewrite -[leRHS]mul1r; apply: ler_wpM2r; first exact: euclidean_exterior_gram_nonnegative.
  exact: exprn_ile1 (normr_ge0 t) ht.
pose D := C + b L / 2 * (b L + C).
have hD : 0 <= D by rewrite /D; nra.
have hD1 : 0 < D+1 by lra.
move=> eps heps.
have he : 0 < eps / (D+1) by rewrite divr_gt0.
exists (Num.min 1 (eps / (D+1))); split; first by rewrite lt_min ltr01 he.
move=> t /andP [ht0 ht].
have /andP [ht1 htE] : (`|t| < 1) && (`|t| < eps / (D+1)) by move: ht; rewrite lt_min.
pose q := Phi (t *: L).
have hq : 0 <= q := sqrtr_ge0 _.
have hq1 : 0 < q+1 by lra.
have hqi : 0 <= (q+1)^-1 <= 1.
  apply/andP; split; first by rewrite invr_ge0; exact: ltW hq1.
  have hqL : 1 <= q+1 by lra.
  by rewrite invr_le1 ?unitfE ?gt_eqF //.
have hS : q ^+ 2 = 1 + t ^+ 2 * b L + t ^+ 4 * E t.
  rewrite /q /mk2_7_2_area_integrand sqr_sqrtr
    ?(ltW (mk2_7_2_area_radicand_positive _)) //.
  exact: area_integrand_radicand_on_line.
have hL : q - 1 = (t ^+ 2 * b L + t ^+ 4 * E t) / (q+1).
  have h := hS.
  rewrite expr2 in h.
  apply: (mulIf (lt0r_neq0 hq1)); rewrite divfK ?gt_eqF //; nra.
have ht4 : `|t| ^+ 4 <= `|t| ^+ 2.
  exact: (ler_wiXn2l (normr_ge0 t) (ltW ht1) (isT : (2<=4)%N)).
have hLnorm : `|q-1| <= `|t| ^+ 2 * (b L + C).
  rewrite hL normrM (ger0_norm (andP hqi).1).
  apply: le_trans (ler_pM (normr_ge0 (t ^+ 2 * b L + t ^+ 4 * E t))
    (andP hqi).1 (ler_normD _ _) (andP hqi).2) _.
  rewrite mulr1 (normrM (t ^+ 2)) (normrM (t ^+ 4))
    !normrX (ger0_norm hb) mulrDr.
  apply: lerD (lexx _) _.
  exact: (ler_pM (exprn_ge0 4 (normr_ge0 t)) (normr_ge0 (E t)) ht4 (hE t (ltW ht1))).
have hR : q - (1 + t ^+ 2 * (b L / 2)) =
    (t ^+ 4 * E t - t ^+ 2 * (b L / 2) * (q - 1)) / (q+1).
  apply: (mulIf (lt0r_neq0 hq1)); rewrite divfK ?gt_eqF //.
  have h := hS; rewrite [q ^+ 2]expr2 in h.
  nra.
have hBound : `|q - (1 + t ^+ 2 * (b L / 2))| <= D * `|t| ^+ 4.
  rewrite hR normrM (ger0_norm (andP hqi).1).
  apply: le_trans (ler_pM (normr_ge0 (t ^+ 4 * E t - t ^+ 2 * (b L / 2) * (q - 1)))
    (andP hqi).1 (ler_normB _ _) (andP hqi).2) _.
  rewrite mulr1 (normrM (t ^+ 4)) (normrM (t ^+ 2 * (b L / 2)))
    (normrM (t ^+ 2)) !normrX.
  have hhalf : 0 <= b L / 2 by rewrite divr_ge0 // ler0n.
  rewrite (ger0_norm hhalf).
  have h1 := ler_wpM2l (exprn_ge0 4 (normr_ge0 t)) (hE t (ltW ht1)).
  have h2 := ler_wpM2l (mulr_ge0 (exprn_ge0 2 (normr_ge0 t)) hhalf) hLnorm.
  apply: le_trans (lerD h1 h2) _.
  have heq : `|t| ^+ 4 * C + `|t| ^+ 2 * (b L / 2) *
      (`|t| ^+ 2 * (b L + C)) = D * `|t| ^+ 4.
    rewrite /D -[4%N]/(2+2)%N exprD; ring.
  by rewrite heq.
apply: le_trans hBound _.
have hsmall : D * `|t| <= eps.
  have hDle : D <= D+1 by rewrite lerDl.
  apply: le_trans (ler_wpM2r (normr_ge0 t) hDle) _.
  move: (ltW htE); rewrite ler_pdivlMr //.
  by rewrite [`|t| * (D+1)]mulrC.
have h43 : `|t| ^+ 4 <= `|t| ^+ 3.
  exact: (ler_wiXn2l (normr_ge0 t) (ltW ht1) (isT : (3<=4)%N)).
apply: le_trans (ler_wpM2l hD h43) _.
by rewrite exprS mulrA; exact: (ler_wpM2r (exprn_ge0 _ (normr_ge0 t)) hsmall).
Qed.
End Radicand.
