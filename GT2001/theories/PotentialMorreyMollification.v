(** Gilbarg and Trudinger (2001), Theorems 7.17 and 7.26(ii).
    Interior mollification supplies classical approximants on any
    strictly smaller concentric ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormedTopology InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP NormClassOneUP NormClassOneRestriction NormOpenDomainLaws
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  MeasureUP MeasureRestriction TopologicalBorel MetricClosedBalls
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpClosure TotalScalarLpLattice
  FunctionLatticeSeminormUP.
From GT2001 Require Import WeakDerivative LocalMollification SobolevTraceGradientApproximation
  SobolevClassicalGradient SobolevGradientLength MollificationLpRestriction.
From GT2001 Require Import MollificationGradientConvergence.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorBalls.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Variable c : T.
Local Notation B r := [set x : T | NX (x-c) < r].

Lemma gt_ball_norm_domain_interior (r : R) x :
  B r x -> norm_domain_interior NX (B r) x.
Proof.
exact: (@norm_open_ball_domain_interior R X NX (inner_norm_real_norm hX) c r x).
Qed.

Lemma gt_ball_lebesgue_measurable (r : R) : measure_measurable Leb (B r).
Proof.
have e : B r = [set x : T | mdist c x < r].
  by apply/seteqP; split=> x /=; rewrite inner_metric_distanceE -opprB inner_normN.
rewrite e.
apply: euclidean_borel_measurable; apply: open_borel_set.
exact: metric_open_ball_open.
Qed.

Lemma gt_ball_concentric_interior_margin (s r d : R) :
  s+d < r -> B s `<=` @gt_7_3_interior_domain R n (B r) d.
Proof.
move=> hd x hx.
change (is_true (NX (x-c) < s)) in hx.
exists ((d+r-s)/2); split; first by lra.
move=> y hy.
have e : y-c=(y-x)+(x-c) by rewrite addrA subrK.
change (is_true (NX (y-c) < r)).
rewrite e; apply: le_lt_trans (inner_norm_triangle hX _ _) _; lra.
Qed.
Lemma gt_ball_lp_restriction (p s r : R) (f : X -> R) :
  1 <= p -> s <= r -> total_scalar_lp (measure_restrict Leb (B r)) p%:E f ->
  total_scalar_lp (measure_restrict Leb (B s)) p%:E f /\
  finite_total_scalar_lp_norm (measure_restrict Leb (B s)) p%:E f <=
  finite_total_scalar_lp_norm (measure_restrict Leb (B r)) p%:E f.
Proof.
move=> hp hs hf.
pose nu := measure_restrict Leb (B r).
have hm := @euclidean_lebesgue_is_measure R n.
have hEq : measure_restrict nu (B s) = measure_restrict Leb (B s).
  apply: funext=> E; rewrite /nu /measure_restrict.
  congr (Leb _); apply/seteqP; split; first by move=> x [_ hx].
  move=> x [hx hE]; split; last by split.
  exact: lt_le_trans hx hs.
have hA := @measure_restrict_measurable R T Leb (B r) (B s) (gt_ball_lebesgue_measurable s).
have h := @gt_7_2_restriction_lp_bound R T nu (measure_restrict_is_measure hm (B r)) p hp (B s) hA f hf.
by rewrite hEq in h.
Qed.
End InteriorBalls.

Section Mollification.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Variables (c : T) (p s r : R).
Local Notation B a := [set x : T | NX (x-c) < a].
Local Notation mu a := (measure_restrict Leb (B a)).
Local Notation hM a := (measure_restrict_is_measure hm (B a)).
Local Notation L a t := (total_scalar_lp (mu a) t%:E).
Local Notation N a t := (finite_total_scalar_lp_norm (mu a) t%:E).
Local Notation U := (B r).
Local Notation hU := (@gt_ball_norm_domain_interior R n c r).
Local Notation A := (B s).
Local Notation O := (B ((s+r)/2)).
Variables (f : X -> R) (w : 'I_n -> X -> R).
Local Notation W x := ([ffun j => w j x] : X).
Local Notation G D x := (@gt_classical_gradient R n D x).

Section MixedExponents.
Variable t : R.

Theorem gt_7_26_interior_ball_classical_approximants_mixed :
  (0 < n)%N -> 1 < t -> 1 < p -> s < r -> L r t f ->
  (forall j, L r p (w j) /\ @has_weak_derivative R n U hU 1%N
    (gt_one_coordinate_multiindex j) f (w j)) ->
  exists (v : nat -> X -> R) (D : nat -> X -> Hom X R^o),
    (forall i, is_norm_class_one_field NX NS O (v i) (D i)) /\
    (forall i, L s t (v i)) /\
    (forall i j, L s p (fun x => G (D i) x j)) /\
    forall e, 0 < e -> exists k, forall i, (k <= i)%N ->
      N s t (fun x => v i x-f x) < e /\
      N s p (fun x => NX (G (D i) x-W x)) < e.
Proof.
move=> hn ht hp hs hf hw.
pose rho := (r-s)/4.
have hrho : 0 < rho by rewrite /rho divr_gt0 ?subr_gt0 ?ltr0n.
have hMid : (s+r)/2+rho < r by rewrite /rho; lra.
have hSA : s+rho < r by lra.
have hVA := @gt_ball_concentric_interior_margin R n c s r rho hSA.
have hVO h : 0 < h -> h < rho -> O `<=` @gt_7_3_interior_domain R n U h.
  move=> hh hhr; apply: gt_ball_concentric_interior_margin; lra.
have hAM := @gt_ball_lebesgue_measurable R n c s.
have hUM := @gt_ball_lebesgue_measurable R n c r.
have [g [J [hJ hG]]] := @gt_7_6_mollification_gradient_converges_mixed R n U hU hUM
    A p rho hAM hrho hVA f w t hn ht hp hf hw.
pose e (i : nat) := (i.+1%:R : R)^-1.
have he i : 0 < e i by rewrite /e invr_gt0 ltr0n.
have hChoose i : exists h : R, 0 < h /\ h < rho /\
    (L s t (fun x => g h x-f x) /\ N s t (fun x => g h x-f x) < e i) /\
    (L s p (fun x => NX (G (J h) x-W x)) /\ N s p (fun x => NX (G (J h) x-W x)) < e i) /\
    (forall j, L s p (fun x => G (J h) x j-w j x)).
  have [d [hd hD]] := hG (e i) (he i).
  pose h := Num.min d rho/2.
  have hm0 : 0 < Num.min d rho by rewrite lt_min hd hrho.
  have hh : 0 < h by rewrite /h divr_gt0 ?ltr0n.
  have hhM : h < Num.min d rho by rewrite /h ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
  move: hhM; rewrite lt_min=> /andP [hhd hhr].
  by exists h; split=> //; split=> //; exact: hD.
have [h hh] := choice hChoose.
exists (fun i => g (h i)), (fun i => J (h i)); split.
  move=> i; exact: (@norm_class_one_field_open_restriction R X R^o NX NS
    (@gt_7_3_interior_domain R n U (h i)) O _ _ (hVO (h i) (hh i).1 (hh i).2.1)
    (@gt_ball_norm_domain_interior R n c ((s+r)/2)) (hJ (h i) (hh i).1)).
have hR0 k a : 1 <= k -> L r k a -> L s k a.
  by move=> hk ha; exact: (@gt_ball_lp_restriction R n c k s r a hk (ltW hs) ha).1.
have hAdd k (u v : X -> R) : L s k (fun x => u x-v x) -> L s k v -> L s k u.
  move=> hu hv.
  have H := @total_scalar_lp_add R T (mu s) (hM s) k%:E _ _ hu hv.
  have eU : (fun x : X => (u x-v x)+v x) = u by apply: funext=> x; rewrite subrK.
  by rewrite eU in H.
split.
  by move=> i; exact: (@hAdd t _ _ (hh i).2.2.1.1 (@hR0 t _ (ltW ht) hf)).
split.
  by move=> i j; exact: (@hAdd p _ _ ((hh i).2.2.2.2 j) (@hR0 p _ (ltW hp) (hw j).1)).
move=> b hb.
pose k := Num.Def.archi_bound b^-1.
have hk : b^-1 < k%:R by apply: archi_boundP; rewrite invr_ge0 ltW.
exists k=> i hi.
have heSmall : e i < b.
  have hbInv : 0 < b^-1 by rewrite invr_gt0.
  have hiPos : 0 < (i.+1%:R : R) by rewrite ltr0n.
  have hIunit : (i.+1%:R : R) \in [pred x in GRing.unit | 0 < x].
    by rewrite inE unitfE gt_eqF.
  have hBunit : b^-1 \in [pred x in GRing.unit | 0 < x].
    by rewrite inE unitfE gt_eqF.
  rewrite -[b]invrK /e (ltr_pV2 hIunit hBunit).
  apply: lt_le_trans hk _; rewrite ler_nat; exact: leq_trans hi (leqnSn i).
exact: conj (lt_trans (hh i).2.2.1.2 heSmall) (lt_trans (hh i).2.2.2.1.2 heSmall).
Qed.
End MixedExponents.

Theorem gt_7_26_interior_ball_classical_approximants :
  (0 < n)%N -> 1 < p -> s < r -> L r p f ->
  (forall j, L r p (w j) /\ @has_weak_derivative R n U hU 1%N
    (gt_one_coordinate_multiindex j) f (w j)) ->
  exists (v : nat -> X -> R) (D : nat -> X -> Hom X R^o),
    (forall i, is_norm_class_one_field NX NS O (v i) (D i)) /\
    (forall i, L s p (v i)) /\
    (forall i j, L s p (fun x => G (D i) x j)) /\
    forall e, 0 < e -> exists k, forall i, (k <= i)%N ->
      N s p (fun x => v i x-f x) < e /\
      N s p (fun x => NX (G (D i) x-W x)) < e.
Proof.
move=> hn hp hs hf hw.
exact: (@gt_7_26_interior_ball_classical_approximants_mixed p hn hp hp hs hf hw).
Qed.
End Mollification.
