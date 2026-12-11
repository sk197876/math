(** Federer (1969), 5.2.2, p. 533, applied componentwise as in 5.2.15,
    p. 557: if maps g_i of class 1 on U(b, r) with values in R^(n-m)
    have differentials with a common Hölder bound beta and a common
    square-norm bound gamma, and g_i converges uniformly on U(b, r) to
    a continuous map w, then w is of class 1 on U(b, r), Dw satisfies
    the same Hölder bound, and D g_i converges to Dw uniformly on the
    compact subsets of U(b, r). The scalar theorem 5.2.2 is applied to
    the coordinates g_i(.)_j with the distributions of density w_j of
    4.1.1, p. 346. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra.
From Federer Require Import Hom InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormRegularityFiniteSum NormRegularityLinearMaps
  GrassmannAbbreviations FiniteCoordinates FieldCoordinateFunctional
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions
  EuclideanCoordinateMetric EuclideanStiefelInnerSplitting
  HomInnerCoordinates ScalarInnerProduct MeasureRestriction
  PartialFunctionBasic CoveringFamilyUP CurrentMapDifferential EllipticL2
  HolderConstant EllipticInwardBalls EllipticScalarGradient
  EllipticDistributionLimitUP EllipticScalarWeakLimit EllipticTestGradient
  ClassOneWeakHarmonic BallL2Comparisons Federer5214Lemmas
  CoordinateProjection RealPower RegularityVectorWeakLimitAux.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [regularity_hom_subE]: Federer 1.4.1, p. 17, the
    difference of linear maps is evaluated pointwise. *)
Lemma regularity_hom_subE (R : realType) (V W : lmodType R)
    (L M : Hom V W) x : (L - M) x = L x - M x.
Proof. by []. Qed.

(** Source for [regularity_differential_agree]: Federer 3.1.1, p. 209,
    the differential of f at an interior point of A depends only on
    the values of f on A. *)
Lemma regularity_differential_agree (R : realType) (V W : lmodType R)
    (NV : V -> R) (NW : W -> R) (hNV : is_real_norm NV) (A : V -> Prop)
    (f f' : V -> W) a (L : Hom V W) :
  (forall x, A x -> f x = f' x) ->
  has_norm_differential NV NW A f a L -> has_norm_differential NV NW A f' a L.
Proof.
move=> hff [hI hB hRem]; split=> // eps heps.
have [d [hd hb]] := hRem eps heps.
have ha : A a := norm_domain_interior_member hNV hI.
by exists d; split=> // h hA hh; rewrite -hff // -hff //; exact: hb.
Qed.

(** Source for [regularity_real_eq_eps]: two reals whose distance is
    less than every positive number coincide. *)
Lemma regularity_real_eq_eps (R : realType) (a c : R) :
  (forall e, 0 < e -> `|a - c| < e) -> a = c.
Proof.
move=> h; apply/eqP; rewrite -subr_eq0 -normr_eq0; apply/negPn/negP=> hne.
have hpos : 0 < `|a - c| by rewrite lt_def hne normr_ge0.
by have := h _ hpos; rewrite ltxx.
Qed.

Section RegularityVectorWeakLimit.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hG := (elliptic_scalar_gradient_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NG := (inner_norm hG).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation TG := (inner_metric_space hG).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation U := (@metric_open_ball R T).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).
Local Notation grad := (@elliptic_scalar_gradient R m).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).

Let basis_norm (i : 'I_m) : NX (e i) = 1.
Proof.
apply: (inner_norm_value _ ler01).
rewrite euclidean_inner_basis.
by rewrite /coordinate_basis ffunE eqxx expr1n.
Qed.

(** Source for [regularity_scalar_form_norm_square]: Federer 1.7.9,
    p. 35, the square of the norm of a linear form L on R^m is the sum
    of the squares of L(e_i). *)
Lemma regularity_scalar_form_norm_square (L : Hom X R^o) :
  NG L ^+ 2 = \sum_(i < m) L (e i) ^+ 2.
Proof.
rewrite inner_norm_sqr /elliptic_scalar_gradient_product.
rewrite (@hom_inner_orthonormal_sum R X R^o _ _ hX (scalar_inner_productP R)
  m e (@coordinate_basisP R m) m e (@coordinate_basisP R m)
  (@euclidean_coordinate_orthonormal_family R m)).
by apply: eq_bigr=> i _; rewrite expr2.
Qed.

(** Source for [regularity_coordinate_form_norm]: Federer 1.7.9,
    p. 35, the j-th coordinate form of L in Hom(R^m, R^(n-m)) has norm
    at most |L|. *)
Lemma regularity_coordinate_form_norm (L : H) (Ls : Hom X R^o) (j : 'I_k) :
  (forall i, Ls (e i) = L (e i) j) -> NG Ls <= NH L.
Proof.
move=> hL.
rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative //.
rewrite regularity_scalar_form_norm_square elliptic_hom_norm_square.
apply: ler_sum=> i _; rewrite hL (bigD1 j) //= lerDl.
by apply: sumr_ge0=> l _; exact: sqr_ge0.
Qed.

(** Source for [regularity_hom_coordinate_bound]: Federer 1.7.9,
    p. 35, a bound eps on all entries L(e_i)_j gives
    |L|^2 <= m k eps^2. *)
Lemma regularity_hom_coordinate_bound (L : H) (eps : R) :
  (forall i j, `|L (e i) j| <= eps) -> NH L ^+ 2 <= (m * k)%:R * eps ^+ 2.
Proof.
move=> hL; rewrite elliptic_hom_norm_square.
apply: (@le_trans _ _ (\sum_(i < m) \sum_(j < k) eps ^+ 2)).
  apply: ler_sum=> i _; apply: ler_sum=> j _.
  rewrite -[_ ^+ 2]ger0_norm ?sqr_ge0 // normrX !expr2.
  exact: ler_pM (normr_ge0 _) (normr_ge0 _) (hL i j) (hL i j).
by rewrite !sumr_const !card_ord -mulrnA mulr_natl mulnC.
Qed.

(** Source for [regularity_vector_weak_limit]: Federer 5.2.2, p. 533,
    applied to each coordinate, as in 5.2.15, p. 557: the uniform
    limit w of maps g_i of class 1 on U(b, r) whose differentials have
    the common Hölder bound beta and square-norm bound gamma is of
    class 1 on U(b, r); Dw has the Hölder bound beta, and D g_i
    converges to Dw uniformly on compact subsets of U(b, r). *)
Lemma regularity_vector_weak_limit (b : T) (r : R) (g : nat -> X -> Y)
    (w : X -> Y) (delta beta gamma : R) :
  0 < r -> 0 < delta -> delta <= 1 ->
  (forall i, norm_class GX GY (U b r) (g i) 1%N) ->
  (forall i, is_holder_bound (U b r) (D (U b r) (g i) : T -> TH) delta beta) ->
  (forall i,
    (elliptic_ball_l2_norm b r (Ht (D (U b r) (g i))) <= gamma%:E)%E) ->
  norm_class_zero NX NY (U b r) w ->
  (forall e, 0 < e -> exists N, forall i, (N <= i)%N ->
     forall x, U b r x -> NY (g i x - w x) < e) ->
  norm_class GX GY (U b r) w 1%N /\
  is_holder_bound (U b r) (D (U b r) w : T -> TH) delta beta /\
  elliptic_compact_uniform_limit_on (U b r)
    (fun i => (D (U b r) (g i) : T -> TH)) (D (U b r) w : T -> TH).
Proof.
move=> hr hd hd1 hg hHol hL2 hw hcvg.
set U0 := U b r.
have hU x : U0 x -> norm_domain_interior NX U0 x.
  exact: (@elliptic_euclidean_ball_interior R m b r x).
have hDg i : norm_class_zero NX NH U0 (D U0 (g i)).
  exact: elliptic_gradient_hilbert_continuous (hg i).
have hgrad i j x a : U0 x ->
    grad U0 (fun y => g i y j) x (e a) = D U0 (g i) x (e a) j.
  move=> hx; have h0 := elliptic_class_one_coordinate_gradient (hg i) a j hx.
  exact h0.
have hcmp i j x y : U0 x -> U0 y ->
    NG (grad U0 (fun z => g i z j) x - grad U0 (fun z => g i z j) y) <=
    NH (D U0 (g i) x - D U0 (g i) y).
  move=> hx hy; apply: (@regularity_coordinate_form_norm
    (D U0 (g i) x - D U0 (g i) y) _ j)=> a.
  by rewrite !regularity_hom_subE hgrad // hgrad // !ffunE.
have hcmp0 i j x : U0 x ->
    NG (grad U0 (fun z => g i z j) x) <= NH (D U0 (g i) x).
  move=> hx; apply: (@regularity_coordinate_form_norm (D U0 (g i) x) _ j).
  move=> a.
  exact: hgrad.
have hGc i j : norm_class_zero NX NG U0 (grad U0 (fun z => g i z j)).
  move=> a ha; have [hI hC] := hDg i a ha; split=> // eps heps.
  have [d [hd0 hb]] := hC eps heps; exists d; split=> // h hh hn.
  exact: le_lt_trans (hcmp i j _ _ hh ha) (hb h hh hn).
have hHolS i j : is_holder_bound U0
    (fun x => (grad U0 (fun z => g i z j) x : TG)) delta beta.
  split; first exact: (hHol i).1.
  move=> x y hx hy.
  exact: le_trans (hcmp i j x y hx hy) ((hHol i).2 x y hx hy).
have hgM i := @elliptic_ball_l2_from_class_zero R m H Q hH U0 (D U0 (g i))
  b r (fun _ h => h) (hDg i).
have hGM i j := @elliptic_ball_l2_from_class_zero R m (Hom X R^o) _ hG U0
  (grad U0 (fun z => g i z j)) b r (fun _ h => h) (hGc i j).
have hL2S i j : (elliptic_l2_norm (measure_restrict mu U0)
    (partial_function_total
      (fun x : T => (grad U0 (fun z => g i z j) x : TG))) <= gamma%:E)%E.
  have hn0 := elliptic_l2_norm_nonnegative
    (measure_restrict_is_measure hm U0) (hgM i).
  have hfin : elliptic_ball_l2_norm b r (Ht (D U0 (g i))) \is a fin_num.
    by rewrite ge0_fin_numE // (le_lt_trans (hL2 i)) // ltry.
  have hpt x : U0 x ->
      NG (grad U0 (fun z => g i z j) x) <= 1 * NH (D U0 (g i) x).
    by move=> hx; rewrite mul1r; exact: hcmp0.
  have hdom := elliptic_ball_l2_dominated ler01 (hGM i j) (hgM i)
    (esym (fineK hfin)) hpt.
  apply: le_trans hdom _.
  by rewrite mul1r fineK //; exact: hL2 i.
have hfc i j : norm_class GX GS U0 (fun x => g i x j) 1%N.
  exact: elliptic_class_one_coordinate (hg i) j.
have hw0 : norm_class GX GY U0 w 0%N.
  exact: (@norm_class_zeroP R X Y NX NY GX GY U0 w).2 hw.
have hwj j : norm_class GX GS U0 (fun x => w x j) 0%N.
  exact: (@norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS U0 w
    (field_coordinate_functional j) 0%N (elliptic_coordinate_bounded R j)
    hw0).
have hconvj j e0 : 0 < e0 -> exists N, forall i, (N <= i)%N ->
    forall x, U0 x -> `|g i x j - w x j| < e0.
  move=> he0; have [N hN] := hcvg e0 he0; exists N=> i hi x hx.
  apply: le_lt_trans (hN i hi x hx).
  have h := euclidean_coordinate_norm_bound j (g i x - w x).
  by rewrite !ffunE in h.
have hEx j : exists q : T -> real_line_metric R,
    norm_class GX GS U0 q 1%N /\
    elliptic_compact_uniform_limit_on U0
      (fun i (x : T) => (g i x j : real_line_metric R)) q /\
    elliptic_compact_uniform_limit_on U0
      (fun i (x : T) => (grad U0 (fun z => g i z j) x : TG))
      (fun x : T => (grad U0 q x : TG)).
  have [Tj [_ hLim]] := @regularity_uniform_distribution_limit R m U0 hU
    (fun i x => g i x j) (fun x => w x j)
    (fun i => norm_class_lower (leq0n 1) (hfc i j)) (hwj j) (hconvj j).
  have [q [hq1 [_ [_ [_ [hqu hqg]]]]]] := federer_5_2_2 hd hd1
    (fun i => hfc i j) (fun i => hHolS i j) (fun i => hL2S i j) hLim.
  by exists q.
have [q hq] := choice hEx.
have hqw j x : U0 x -> q j x = w x j.
  move=> hx; apply: regularity_real_eq_eps=> e0 he0.
  have he2 : 0 < e0 / 2 by rewrite divr_gt0.
  have hK1U : [set x : T] `<=` U0 by move=> y ->.
  have [N1 _ hN1] := (hq j).2.1 _ (@compact_set1 _ (x : T)) hK1U _ he2.
  have [N2 hN2] := hconvj j _ he2.
  have h1 := hN1 (maxn N1 N2) (leq_maxl _ _) x erefl.
  have h2 := hN2 (maxn N1 N2) (leq_maxr _ _) x hx.
  rewrite real_line_metric_distanceE in h1.
  apply: le_lt_trans (ler_distD (g (maxn N1 N2) x j) _ _) _.
  by rewrite [e0](splitr e0) ltrD.
pose wt x := \sum_(j < k) (q j x : R^o) *: v j.
have hwt : norm_class GX GY U0 wt 1%N.
  apply: (@norm_class_finite_sum R X Y NX NY GX GY U0 'I_k
    (fun j x => (q j x : R^o) *: v j) 1%N hU)=> j.
  apply: (@norm_class_scalar_product R X Y NX NY GX GY U0 (q j)
    (fun _ => v j) 1%N (hq j).1).
  exact: norm_class_constant hU.
have hexp (y : Y) : \sum_(j < k) y j *: v j = y.
  apply/ffunP=> l; rewrite sum_ffunE (bigD1 l) //= big1 => [|j hj].
    by rewrite !ffunE eqxx addr0; exact: mulr1.
  have hlj : (l == j) = false by rewrite eq_sym; exact: negbTE.
  by rewrite !ffunE hlj; exact: mulr0.
have hw1 : norm_class GX GY U0 w 1%N.
  apply: (@norm_class_domain_agreement R X Y NX NY GX GY U0 wt w 1%N _ hwt).
  move=> x hx; rewrite /wt -[RHS]hexp.
  by apply: eq_bigr=> j _; rewrite hqw.
have hDw j x a : U0 x -> D U0 w x (e a) j = grad U0 (q j) x (e a).
  move=> hx; rewrite -(elliptic_class_one_coordinate_gradient hw1 a j hx).
  have [F hF] := (@norm_class_firstP R X R^o NX NS GX GS U0 (q j)).1
    (hq j).1.
  have hdq := norm_class_one_differential hF hx.
  rewrite (elliptic_scalar_gradient_correct hdq).
  rewrite (elliptic_scalar_gradient_correct
    (@regularity_differential_agree R X R^o NX NS GX U0 (q j)
      (fun y => w y j) x (F x) (fun y hy => hqw j y hy) hdq)).
  by [].
have hDcu : elliptic_compact_uniform_limit_on U0
    (fun i => (D U0 (g i) : T -> TH)) (D U0 w : T -> TH).
  move=> K hK hKU e0 he0.
  pose n := (m * k)%:R : R.
  have hn : 0 <= n by exact: ler0n.
  have hc : 0 < n + 1 by rewrite ltr_wpDl.
  pose eps := e0 / (n + 1).
  have heps : 0 < eps by rewrite divr_gt0.
  have hepsE : e0 = (n + 1) * eps by rewrite /eps mulrC divfK // gt_eqF.
  have hj j : \forall i \near \oo, forall x, K x ->
      mdist (grad U0 (q j) x : TG) (grad U0 (fun z => g i z j) x : TG) < eps.
    exact: (hq j).2.2 K hK hKU eps heps.
  apply: filterS (filter_forall _ hj)=> i hi x hx.
  have hxU := hKU x hx.
  change (NH (D U0 w x - D U0 (g i) x) < e0).
  have hb : NH (D U0 w x - D U0 (g i) x) ^+ 2 <= n * eps ^+ 2.
    apply: regularity_hom_coordinate_bound=> a j.
    rewrite regularity_hom_subE !ffunE hDw // -hgrad //.
    rewrite -regularity_hom_subE.
    apply: le_trans (elliptic_scalar_gradient_apply_bound _ _) _.
    rewrite basis_norm mulr1; exact: ltW (hi j x hx).
  have hz := inner_norm_nonnegative hH (D U0 w x - D U0 (g i) x).
  move: hb hz; rewrite hepsE.
  set z := NH _ => hb hz.
  nra.
split; first exact: hw1.
split; last exact: hDcu.
split; first exact: (hHol 0%N).1.
move=> x y hx hy.
apply/ler_addgt0Pr=> e0 he0.
have he2 : 0 < e0 / 2 by rewrite divr_gt0.
have hKx : [set x : T] `<=` U0 by move=> z ->.
have hKy : [set y : T] `<=` U0 by move=> z ->.
have [N1 _ hN1] := hDcu _ (@compact_set1 _ (x : T)) hKx _ he2.
have [N2 _ hN2] := hDcu _ (@compact_set1 _ (y : T)) hKy _ he2.
pose i := maxn N1 N2.
have h1 := hN1 i (leq_maxl _ _) x erefl.
have h2 := hN2 i (leq_maxr _ _) y erefl.
have h3 := (hHol i).2 x y hx hy.
have ht1 := @inner_distance_triangle R H Q hH (D U0 (g i) x)
  (D U0 w x) (D U0 w y).
have ht2 := @inner_distance_triangle R H Q hH (D U0 (g i) y)
  (D U0 (g i) x) (D U0 w y).
rewrite (@inner_distance_sym R H Q hH (D U0 (g i) y)) in ht2.
pose dH := @inner_distance R H Q hH.
have h1' : dH (D U0 w x) (D U0 (g i) x) < e0 / 2 := h1.
have h2' : dH (D U0 w y) (D U0 (g i) y) < e0 / 2 := h2.
have h3' : dH (D U0 (g i) x) (D U0 (g i) y) <=
  beta * real_power (mdist x y) delta := h3.
have ht1' : dH (D U0 w x) (D U0 w y) <=
  dH (D U0 w x) (D U0 (g i) x) + dH (D U0 (g i) x) (D U0 w y) := ht1.
have ht2' : dH (D U0 (g i) x) (D U0 w y) <=
  dH (D U0 (g i) x) (D U0 (g i) y) + dH (D U0 w y) (D U0 (g i) y) := ht2.
suff hs : dH (D U0 w x) (D U0 w y) <=
  beta * real_power (mdist x y) delta + e0 by exact: hs.
lra.
Qed.
End RegularityVectorWeakLimit.
