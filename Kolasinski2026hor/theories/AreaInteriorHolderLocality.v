(** MK2, Lemma 7.6. Near every point of the original ball,
    the classical representative has a half-Hölder differential. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP InnerNormInequalities
  NormRegularity NormRegularityOperations NormClassOneUP DifferenceQuotientBasics
  CurrentMapDifferential CurrentClassOneMapDifferential FiniteCoordinates RealPower HolderConstant
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction RestrictedApproximateTangent TotalScalarLpUP.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification MollificationLpRestriction.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction.
From MK2 Require Import AreaClassicalRepresentativeGluing AreaSobolevContinuousVector.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHolderLocality.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation e := (@coordinate_basis R m).
Local Notation Wk a r i := (has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i)).
Local Notation D := (@current_map_differential R m k).

Theorem mk2_7_6_locally_holder_classical_gradient (a : T) (r p : R)
    (u v : X -> Y) (F : X -> H) :
  (0 < m)%N -> 0 < r -> m%:R < p ->
  (forall j, L (B a r) (2:R) (fun x => u x j)) ->
  (forall i j, L (B a r) (2:R) (fun x => F x (e i) j) /\
    Wk a r i (fun x => u x j) (fun x => F x (e i) j)) ->
  (forall s, 0 < s -> s < r ->
    forall i j l, exists w, L (B a s) p w /\ Wk a s l (fun x => F x (e i) j) w) ->
  norm_class GX GY (B a r) v 1%N ->
  measure_almost_everywhere (mu (B a r)) [set x : T | v x=u x] ->
  forall b, B a r b -> exists s : R, 0 < s /\ B b s `<=` B a r /\
    (@holder_constant R T TH (B b s) (D (B b s) v) (1-m%:R/p) < +oo)%E.
Proof.
move=> hm0 hr hmP hu hF hW hv hAE b hb.
pose rho := NX (b-a).
pose t := (rho+r)/2.
have hRho : 0 <= rho := inner_norm_nonnegative hX _.
have hbr : rho < r := hb.
have ht : 0 < t by rewrite /t; lra.
have htr : t < r by rewrite /t; lra.
pose delta := t-rho.
have hd : 0 < delta by rewrite /delta /t; lra.
pose U := B a r.
pose V := B a t.
pose W := B b delta.
have hWV : W `<=` V.
  move=> x hx.
  have he : x-a=(x-b)+(b-a) by rewrite addrA subrK.
  change (NX (x-a) < t); rewrite he.
  apply: le_lt_trans (inner_norm_triangle hX _ _) _.
  have hx0 : NX (x-b) < t-rho := hx.
  change (NX (x-b)+rho < t); lra.
have hVU : V `<=` U by move=> x hx; exact: lt_trans hx htr.
have hWU := subset_trans hWV hVU.
have hWM := @gt_ball_lebesgue_measurable R m b delta.
have restrict (U0 : set T) z q : W `<=` U0 -> 1 <= q -> L U0 q z -> L W q z.
  move=> hS hq hL.
  have hM := @measure_restrict_measurable R T Leb U0 W hWM.
  have h := (@gt_7_2_restriction_lp_bound R T (mu U0) (hm U0) q hq W hM z hL).1.
  have eqM : measure_restrict (mu U0) W=mu W by rewrite measure_restrict_intersection setIidr ?hS.
  by rewrite eqM in h.
have hu2 j := restrict U _ 2 hWU (ler1n R 2) (hu j).
have hF2 i j : L W (2:R) (fun x => F x (e i) j) /\ Wk b delta i (fun x => u x j) (fun x => F x (e i) j).
  split; first exact (restrict U _ 2 hWU (ler1n R 2) (hF i j).1).
  exact: (@giusti_10_3_weak_derivative_restrict R m W U (hB b delta) (hB a r) hWU 1%N
    (gt_one_coordinate_multiindex i) _ _ (hF i j).2).
pose J := [the finType of (('I_m * 'I_k) * 'I_m)%type].
have [w hw] := choice (fun z : J => hW t ht htr z.1.1 z.1.2 z.2).
have hp : 1 <= p by apply: le_trans _ (ltW hmP); rewrite ler1n; exact hm0.
have hwP i j l : L W p (w ((i,j),l)) /\ Wk b delta l (fun x => F x (e i) j) (w ((i,j),l)).
  have h := hw ((i,j),l); split; first exact (restrict V _ p hWV hp h.1).
  exact: (@giusti_10_3_weak_derivative_restrict R m W V (hB b delta) (hB a t) hWV 1%N
    (gt_one_coordinate_multiindex l) _ _ h.2).
pose d := delta/2.
have hd0 : 0 < d by rewrite /d divr_gt0 ?ltr0n.
have hdd : d < delta by rewrite /d; lra.
have [f [Df [hf [hfAE [_ [M [hM hHolder]]]]]]] := @mk2_7_6_holder_weak_hessian_vector R m k
  b d delta p u F (fun i j l => w ((i,j),l)) hm0 hmP hd0 hdd hu2 hF2 hwP.
pose Q := B b d.
pose S := B b (d/2).
have hQU : Q `<=` U by move=> x hx; apply: hWU; exact: lt_trans hx hdd.
have hd2 : 0 < d/2 by rewrite divr_gt0 ?ltr0n.
have hSQ : S `<=` Q by move=> x hx; apply: lt_le_trans hx _; lra.
have hSU : S `<=` U := subset_trans hSQ hQU.
have hMeq : measure_restrict (mu U) Q=mu Q by rewrite measure_restrict_intersection setIidr ?hQU.
have hvAE : measure_almost_everywhere (mu Q) [set x : T | v x=u x].
  rewrite -hMeq; exact: (@measure_restrict_almost_everywhere R T (mu U) (hm U) Q _ hAE).
have hSame : forall x, Q x -> f x=v x.
  apply: (@mk2_7_6_continuous_representatives_agree_on_ball R m k b d f v (norm_class_one_zero hf)).
  - have hV1 : norm_class GX GY Q v 1%N := norm_class_open_restriction hQU (hB b d) hv.
    exact (norm_class_continuous hV1).
  apply: (@measure_almost_everywhere_mono R T (mu Q) (hm Q) _ _ _
    (@measure_almost_everywhere_and R T (mu Q) (hm Q) _ _ hfAE hvAE))=> x [h1 h2].
  exact (etrans h1 (esym h2)).
have hf1 : norm_class GX GY Q f 1%N by apply/(norm_class_firstP GX GY); exists Df.
have hD x : S x -> D S v x=Df x.
  move=> hx.
  rewrite (@current_map_differential_open_subset R m k U S v x hv hSU (hB b (d/2) hx)).
  rewrite -(@current_map_differential_open_subset R m k U Q v x hv hQU (hB b d (hSQ x hx))).
  rewrite -(@current_map_differential_domain_agreement R m k Q f v hSame hf1 x (hSQ x hx)).
  exact: (@current_map_differential_unique R m k Q f x (Df x)
    (norm_class_one_differential hf (hSQ x hx))).
exists (d/2); split; first exact hd2.
split; first exact hSU.
apply: le_lt_trans _ (ltry M).
apply: holder_constant_least_finite; split; first exact hM.
move=> x y hx hy.
rewrite !inner_metric_distanceE (hD x hx) (hD y hy).
exact: hHolder x y hx hy.
Qed.
End InteriorHolderLocality.
