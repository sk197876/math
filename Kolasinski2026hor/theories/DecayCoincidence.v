(** Kolasiński, Lemma 9.20. Project the low-density part of
    the cylinder and add the measure of the holes in the good base. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  CoveringFamilyUP MetricClosedBalls LipschitzUP MeasureUP MeasureBasic MeasureSplit BorelRegularMeasureUP
  MetricDensities PartialFunctionUP EuclideanLebesgueDimensions EuclideanHausdorffLebesgue
  HausdorffMeasure HausdorffLipschitzImages FiniteUpperDensityHausdorffBound.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From Menne2012 Require Import Lemma57Statement ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting Section8GradientL2 HeightCylinderGeometry DecayCoincidenceFibre.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCoincidence.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation P := (menne_multiple_point_space (X l) Q).
Variables (mu : set (X n) -> \bar R) (T : projection_grassmann R n k)
  (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (A : set (X n)) (f : E k -> P) (g : E k -> E l).
Variables (r0 rho epsilon : R).
Local Notation good := (@mk2_8_2_X R k l mu p A Q).
Local Notation Y := (good `&` [set x : X k | f x = menne_repeated_point Q (g x : X l)]).
Local Notation ball := (@metric_closed_ball R (X k) (0:X k) rho).
Local Notation C r := (@mk2_closed_cylinder R n k T (0:X n) r r0).
Local Notation stratum := [set z : X n | partial_function_graph (metric_density k mu) z (Q%:R : R)%:E].
Local Notation low := ((C rho `\` stratum) `&` [set z : X n | (1 <= upper_metric_density k mu z)%E]).

Local Lemma density_one_mass (B : set (X n)) :
  is_measure mu -> is_borel_regular_measure mu -> (mu setT < +oo)%E ->
  (forall z, B z -> (1 <= upper_metric_density k mu z)%E) -> (H B <= mu B)%E.
Proof.
move=> measure_mu regular_mu finite_mu density.
have estimate t : 0 < t -> t < 1 -> (H B <= (t^-1)%:E*mu B)%E.
  move=> t0 t1; apply: (@finite_upper_density_hausdorff_bound R (X n) k mu B t measure_mu regular_mu finite_mu t0).
  move=> z Bz; apply: lt_le_trans _ (density z Bz).
  change (is_true ((t%:E < (1:R)%:E)%E)); by rewrite lte_fin.
have fin_B : mu B \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_mu B)).
  exact: le_lt_trans (measure_mono measure_mu (subsetT B)) finite_mu.
pose b := fine (mu B).
have b0 : 0 <= b by rewrite -lee_fin fineK //; exact: measure_nonnegative measure_mu B.
have mass_B : mu B = b%:E by rewrite /b fineK.
have finite_H : H B \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative (@hausdorff_measure_is_measure R (X n) k) B)).
  have half0 : 0 < (1/2:R) by rewrite divr_gt0 ?ltr0n.
  have half1 : (1/2:R) < 1 by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
  apply: le_lt_trans (estimate _ half0 half1) _.
  by rewrite mass_B -EFinM ltry.
pose h := fine (H B).
have mass_H : H B = h%:E by rewrite /h fineK.
rewrite mass_H mass_B lee_fin leNgt; apply/negP=> bh.
have h0 := le_lt_trans b0 bh.
have ratio0 : 0 <= b/h := divr_ge0 b0 (ltW h0).
have ratio1 : b/h < 1 by rewrite ltr_pdivrMr // mul1r.
pose t := (1+b/h)/2.
have t0 : 0 < t by rewrite divr_gt0 ?ltr0n ?ltr_wpDr ?ltr01.
have t1 : t < 1.
  rewrite /t ltr_pdivrMr ?ltr0n // mul1r.
  have two : (2:R) = 1+1 by ring.
  by rewrite two ltrD2l.
have larger : b/h < t.
  rewrite /t ltr_pdivlMr ?ltr0n //.
  have twice : b/h*2 = b/h+b/h by ring.
  by rewrite twice ltrD2r.
have inequality := estimate t t0 t1.
rewrite mass_B mass_H -EFinM lee_fin [t^-1*b]mulrC in inequality.
have small : t <= b/h.
  rewrite ler_pdivlMr // mulrC.
  have product := @ler_wpM2r R t (ltW t0) _ _ inequality.
  by rewrite -mulrA mulVf ?lt0r_neq0 // mulr1 in product.
by rewrite leNgt larger in small.
Qed.

Theorem mk2_9_20_coincidence_complement :
  (0 < Q)%N -> mk2_8_2_projections T p q -> A `<=` C r0 ->
  mk2_8_2_f_requirement mu p q A f -> mk2_8_2_g_requirement good f g ->
  is_measure mu -> is_borel_regular_measure mu -> (mu setT < +oo)%E ->
  (L (ball `\` good) <= ((6:R)^+k*epsilon*rho^+k)%:E)%E ->
  (mu (C rho `\` stratum) <= (epsilon*rho^+k)%:E)%E ->
  (L (ball `\` Y) <= (((6:R)^+k+1)*epsilon*rho^+k)%:E)%E.
Proof.
move=> Q0 frame in_C f_req g_req measure_mu regular_mu finite_mu holes small_stratum.
pose project := (fun z : X n => (p z : X k)).
have lips : is_metric_lipschitz_bound setT project 1.
  split; first exact: ler01.
  move=> z w _ _; rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)).
  exact: (menne_projection_contract (mk2_8_2_projections_menne frame) (z-w)).1.
have cover : ball `\` Y `<=` (ball `\` good) `|` (project @` low).
  move=> x [near bad].
  case: (pselect (good x))=> good_x; last by left.
  have [z [j [[Az pz] [/andP [j0 jQ] density]]]] :=
    @mk2_9_20_noncoincident_fibre R k l Q mu p q A f g x Q0 f_req g_req good_x bad.
  right; exists z; last exact: pz.
  have [p_norm q_norm] := mk2_8_2_projections_norms frame z.
  have [_ normal] : N k (p z) <= r0 /\ N l (q z) <= r0.
    by move: (in_C z Az); rewrite /mk2_closed_cylinder /mkset subr0 p_norm
      (linB (hom_eval_linear z)) hom_of_linearE q_norm.
  have tangent : N k (p z) <= rho.
    by rewrite pz; move: near; rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
  split.
  - split.
    + rewrite /mk2_closed_cylinder /mkset subr0 p_norm (linB (hom_eval_linear z)) hom_of_linearE q_norm.
      by split.
    move=> in_stratum.
    have same := EFin_inj (eq_trans (esym density.1) in_stratum.1).
    by move: jQ; rewrite -(ltr_nat R) same ltxx.
  change (is_true ((1:R)%:E <= upper_metric_density k mu z)%E).
  rewrite density.1.
  by rewrite lee_fin ler1n.
have projected := @hausdorff_lipschitz_image_bound R (X n) (X k) project 1 k lips low.
rewrite expr1n mul1e in projected.
have H_mass : (H low <= mu low)%E by apply: density_one_mass measure_mu regular_mu finite_mu _=> z hz; exact: hz.2.
have low_mass : (mu low <= (epsilon*rho^+k)%:E)%E.
  exact: le_trans (@measure_mono R (X n) mu measure_mu low (C rho `\` stratum) (fun _ hz => hz.1)) small_stratum.
have missing := @measure_binary_cover R (X k) L (@euclidean_lebesgue_is_measure R k)
  (ball `\` Y) (ball `\` good) (project @` low) cover.
have geo := le_trans (@euclidean_lebesgue_hausdorff_bound R k (project @` low)) (le_trans projected (le_trans H_mass low_mass)).
have result := le_trans missing (leeD holes geo).
rewrite -EFinD in result.
have regroup : (6:R)^+k*epsilon*rho^+k+epsilon*rho^+k = ((6:R)^+k+1)*epsilon*rho^+k by ring.
by rewrite regroup in result.
Qed.

End DecayCoincidence.
