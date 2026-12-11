(** Gilbarg and Trudinger (2001), Lemma 7.6 and (7.20), p. 152, and
    Lemma 7.7, p. 152. For u with the weak derivative D_i u = w, the
    functions u^+ = max {u, 0}, u^- = min {u, 0} and |u| have the weak
    derivatives of (7.20), and w = 0 almost everywhere on every level
    set {u = c}. As in the printed proof, Lemma 7.5 is applied to
    functions f_m of class 1 approximating t^+, and (7.16) passes to the
    limit; u^- = -(-u)^+ and |u| = u^+ - u^-; Lemma 7.7 follows from
    Du = Du^+ + Du^- and the uniqueness of weak derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerMetric InnerNorm RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormBoundedLinearTopology
  NormClassOneUP NormHigherCurveDerivativeUP Distributions
  EuclideanDistributionMeasureContext MeasureUP MeasureBasic
  MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  LocalUniquenessExample.
From GT2001 Require Import WeakDerivative WeakDerivativeUniqueness
  WeakDensityLocal SobolevTraceGradientApproximation SobolevChainRule
  SobolevPositivePartFunctions SobolevWeakDominatedLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PositivePart.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation alpha i := (gt_one_coordinate_multiindex i).
Local Notation slope c := (@scalar_coefficient_linear_map R R^o c).
Local Notation fm := (@gt_7_6_positive_approximation R).
Local Notation gm := (@gt_7_6_positive_slope R).

(** Source for [gt_7_6_weak_derivative_affine]: D(c u + d) = c Du,
    Lemma 7.5, p. 151, for the affine function t -> c t + d; used for
    u - k and -u in the proofs of Lemmas 7.6 and 7.7, p. 152. *)
Lemma gt_7_6_weak_derivative_affine (c d : R) (u w : X -> R) (i : 'I_n) :
  has_weak_derivative hU (alpha i) u w ->
  has_weak_derivative hU (alpha i) (fun x => c * u x + d)
    (fun x => c * w x).
Proof.
move=> hu.
have hM (t : R^o) : `|slope (c : R^o) 1| <= `|c|.
  by rewrite gt_7_6_slope_value mul1r.
have h := gt_7_5_chain_rule (gt_7_6_affine_class_one c d) hM hu.
have e : (fun x => slope (c : R^o) 1 * w x) = (fun x => c * w x).
  by apply: funext=> x; rewrite gt_7_6_slope_value mul1r.
by rewrite e in h.
Qed.

(** Source for [gt_7_6_positive_part]: Lemma 7.6, p. 152, (7.20) for
    u^+: D u^+ = Du where u > 0 and D u^+ = 0 where u <= 0. *)
Theorem gt_7_6_positive_part (u w : X -> R) (i : 'I_n) :
  has_weak_derivative hU (alpha i) u w ->
  has_weak_derivative hU (alpha i) (fun x => Num.max (u x) 0)
    (fun x => if 0 < u x then w x else 0).
Proof.
move=> hu.
have [_ hw _] := hu.
have hD m : has_weak_derivative hU (alpha i) (fun x => fm m (u x))
    (fun x => gm m (u x) * w x).
  have hM (t : R^o) : `|slope (gm m t : R^o) 1| <= 1.
    by rewrite gt_7_6_slope_value mul1r; exact: gt_7_6_positive_slope_bound.
  have h := gt_7_5_chain_rule (@gt_7_6_positive_approximation_class_one R m)
    hM hu.
  have e : (fun x => slope (gm m (u x) : R^o) 1 * w x) =
      (fun x => gm m (u x) * w x).
    by apply: funext=> x; rewrite gt_7_6_slope_value mul1r.
  by rewrite e in h.
have eV m x : gm m (u x) * w x - (if 0 < u x then w x else 0) =
    (gm m (u x) - (if 0 < u x then 1 else 0)) * w x.
  by case: (0 < u x); rewrite mulrBl ?mul1r ?mul0r.
apply: (@gt_7_6_weak_derivative_dominated_limit R n U hU i
  (fun m x => fm m (u x)) (fun m x => gm m (u x) * w x) _ _ (fun _ => 1)
  (fun x => `|w x| + `|w x|) _ _ _ _ _ _ hD).
- exact: gt_7_6_constant_locally_integrable.
- apply: locally_integrable_add; exact: gt_7_6_absolute_locally_integrable.
- move=> m x; apply: le_trans (gt_7_6_positive_approximation_error m (u x)) _.
  by rewrite invf_le1 ?ltr0n // ler1n.
- move=> m x; rewrite eV normrM.
  have hc : `|gm m (u x) - (if 0 < u x then 1 else 0)| <= 2.
    apply: le_trans (ler_normB _ _) _.
    have h1 := gt_7_6_positive_slope_bound m (u x).
    have h2 : `|(if 0 < u x then 1 else 0) : R| <= 1.
      by case: (0 < u x); rewrite ?normr1 ?normr0 ?ler01.
    lra.
  have := normr_ge0 (w x); nra.
- move=> x eps heps.
  have hq : 0 <= eps^-1 by rewrite invr_ge0 ltW.
  exists (Num.bound eps^-1)=> m hm.
  have hN := archi_boundP hq.
  have hm1 : ((Num.bound eps^-1)%:R <= m.+1%:R :> R).
    by rewrite ler_nat; apply: leq_trans hm _.
  have hl : eps^-1 < m.+1%:R := lt_le_trans hN hm1.
  have hl1 : 1 < m.+1%:R * eps by rewrite -ltr_pdivrMr // div1r.
  apply: le_lt_trans (gt_7_6_positive_approximation_error m (u x)) _.
  by rewrite -div1r ltr_pdivrMr ?ltr0n // mulrC.
move=> x eps heps.
have hk : 0 < `|w x| + 1 by have := normr_ge0 (w x); lra.
have [N hN] := gt_7_6_positive_slope_limit (u x) (divr_gt0 heps hk).
exists N=> m hm; rewrite eV normrM.
have h := hN m hm; rewrite ltr_pdivlMr // in h.
have := normr_ge0 (w x); have := normr_ge0 (gm m (u x) -
  (if 0 < u x then 1 else 0)); nra.
Qed.

(** Source for [gt_7_6_negative_part]: Lemma 7.6, p. 152, (7.20) for
    u^- = -(-u)^+: D u^- = Du where u < 0 and D u^- = 0 where u >= 0. *)
Theorem gt_7_6_negative_part (u w : X -> R) (i : 'I_n) :
  has_weak_derivative hU (alpha i) u w ->
  has_weak_derivative hU (alpha i) (fun x => Num.min (u x) 0)
    (fun x => if u x < 0 then w x else 0).
Proof.
move=> hu.
have h := gt_7_6_weak_derivative_affine (-1) 0
  (gt_7_6_positive_part (gt_7_6_weak_derivative_affine (-1) 0 hu)).
have e1 : (fun x => -1 * Num.max (-1 * u x + 0) 0 + 0) =
    (fun x => Num.min (u x) 0).
  by apply: funext=> x; rewrite !mulN1r !addr0 oppr_max opprK oppr0.
have e2 : (fun x => -1 * (if 0 < -1 * u x + 0 then -1 * w x else 0)) =
    (fun x => if u x < 0 then w x else 0).
  apply: funext=> x; rewrite !mulN1r addr0 oppr_gt0.
  by case: (u x < 0); rewrite ?opprK ?oppr0.
by rewrite e1 e2 in h.
Qed.

(** Source for [gt_7_6_absolute_value]: Lemma 7.6, p. 152, (7.20) for
    |u| = u^+ - u^-: D|u| = Du where u > 0, 0 where u = 0 and -Du where
    u < 0. *)
Theorem gt_7_6_absolute_value (u w : X -> R) (i : 'I_n) :
  has_weak_derivative hU (alpha i) u w ->
  has_weak_derivative hU (alpha i) (fun x => `|u x|)
    (fun x => if 0 < u x then w x else if u x < 0 then - w x else 0).
Proof.
move=> hu.
have h := weak_derivative_add (gt_7_6_positive_part hu)
  (gt_7_6_weak_derivative_affine (-1) 0 (gt_7_6_negative_part hu)).
have e1 : (fun x => Num.max (u x) 0 + (-1 * Num.min (u x) 0 + 0)) =
    (fun x => `|u x|).
  apply: funext=> x; case: (ltrgtP (u x) 0)=> hx.
  - by rewrite add0r mulN1r addr0 ltr0_norm.
  - by rewrite mulr0 !addr0 gtr0_norm.
  by rewrite hx mulr0 !addr0 normr0.
have e2 : (fun x => (if 0 < u x then w x else 0) +
    -1 * (if u x < 0 then w x else 0)) =
    (fun x => if 0 < u x then w x else if u x < 0 then - w x else 0).
  apply: funext=> x; case: (ltrgtP (u x) 0)=> hx.
  - by rewrite add0r mulN1r.
  - by rewrite mulr0 addr0.
  by rewrite mulr0 addr0.
by rewrite e1 e2 in h.
Qed.

(** Source for [gt_7_7_derivative_zero_level]: Lemma 7.7, p. 152: Du = 0
    almost everywhere on any set where u is constant. *)
Theorem gt_7_7_derivative_zero_level (u w : X -> R) (i : 'I_n) (c : R) :
  has_weak_derivative hU (alpha i) u w ->
  measure_almost_everywhere (measure_restrict Leb (U : set XT))
    [set x | u x = c -> w x = 0].
Proof.
move=> hu.
have hs := gt_7_6_weak_derivative_affine 1 (- c) hu.
have hsum := weak_derivative_add (gt_7_6_positive_part hs)
  (gt_7_6_negative_part hs).
have ev : (fun x => Num.max (1 * u x + - c) 0 + Num.min (1 * u x + - c) 0)
    = (fun x => 1 * u x + - c).
  apply: funext=> x; case: (ltrgtP (1 * u x + - c) 0)=> hx.
  - by rewrite add0r.
  - by rewrite addr0.
  by rewrite hx addr0.
rewrite ev in hsum.
have hOpen : @open XT U.
  rewrite openE=> x hx.
  exact ((@norm_domain_interior_neighbourhood R X NX GX U x).1 (@hU x hx)).
have hUM : measure_measurable Leb (U : set XT) :=
  @euclidean_distribution_measure_open R n U hOpen.
pose S x := (if 0 < 1 * u x + - c then 1 * w x else 0) +
  (if 1 * u x + - c < 0 then 1 * w x else 0).
have hZero theta := @gt_7_3_weak_density_difference_test R n 1%N U hU hUM
  (alpha i) (fun x => 1 * u x + - c) (fun x => 1 * w x) S theta hs hsum.
have hAE := @gt_7_3_zero_test_density R n U hU (fun x => 1 * w x - S x)
  hZero.
rewrite /measure_almost_everywhere /measure_restrict.
apply: (measure_null_subset (euclidean_lebesgue_is_measure R n) _ hAE).
move=> x [hx hn]; split=> // hf0; apply: hn=> hux.
move: hf0; rewrite /S /= hux !mul1r subrr ltxx /= addr0 subr0.
by [].
Qed.

End PositivePart.
