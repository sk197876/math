(** MK2, Lemma 6.14, pp. 19–20. A Lipschitz comparison
    gradient on the open ball is measurable and square integrable. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric MetricClosedBalls CoveringFamilyUP
  MeasureUP MeasureRestriction MeasureRestrictionSupport MeasureFiniteClosure
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  BorelFunctionUP TopologicalBorel BorelRegularMeasureUP
  MeasurableFunctionUP PartialFunctionBasic PartialFunctionPreimages
  MeasurableTotalBasic VectorDaniellPairingMeasurability
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarMeasurability
  NormMetricContinuity NormMetricScaleContinuity BoundedSupportLp MeasureLpNorm MeasureSplit
  MeasureLpCountableMeasurability MeasureLpAlmostEquality FunctionLatticeUP.
From GT2001 Require Import PotentialMorreyMollification.
From Federer Require Import BorelFunctionBasic.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonGradientField.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation ST := (real_norm_metric_space (scalar_absolute_value_norm R)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (a : E) (r : R).
Local Notation U := [set x : E | NX (x-a)<r].
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation M f := (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation L2 f := (total_scalar_lp mu 2%:E f).

Theorem mk2_6_14_lipschitz_gradient_on_ball (W : E -> HT) L :
  0 < r -> 0 <= L -> (mu setT < +oo)%E ->
  (forall x y, U x -> U y -> NH (W x-W y) <= L*NX (x-y)) ->
  is_measure_measurable_function mu (partial_function_total W) /\
  L2 (fun x => NH (W x)).
Proof.
move=> hr hL hFinite hLip.
have hU : open U.
  have e : U=metric_open_ball a r.
    by apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
  rewrite e; exact: metric_open_ball_open.
have hPre (V : set HT) : open V -> open (U `&` (W @^-1` V)).
  move=> hV; rewrite openE=> x [hx hWx].
  have [d hd hD] := (proj1 (metricType_numDomainType.nbhs_mdistP x U)) (open_nbhs_nbhs (conj hU hx)).
  have [s hs hS] := (proj1 (metricType_numDomainType.nbhs_mdistP (W x) V)) (open_nbhs_nbhs (conj hV hWx)).
  have hC : 0 < 1+L := ltr_wpDr hL ltr01.
  pose rho : R := Order.min d (s/(1+L)).
  have hdR : rho <= d by rewrite /rho ge_min lexx.
  have hsR : rho <= s/(1+L) by rewrite /rho ge_min lexx orbT.
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP x _)).
  exists rho; first by change (0 < rho); rewrite /rho lt_min hd divr_gt0.
  move=> y hy.
  have hyU : U y := hD y (lt_le_trans hy hdR).
  split=> //; apply: hS.
  change (NH (W x-W y) < s).
  apply: le_lt_trans (hLip x y hx hyU) _.
  have hLC : L <= 1+L by rewrite lerDr ler01.
  apply: le_lt_trans (ler_wpM2r (inner_norm_nonnegative hX (x-y)) hLC) _.
  rewrite mulrC -ltr_pdivlMr //; exact: lt_le_trans hy hsR.
have hW : is_measure_measurable_function mu (partial_function_total W).
  constructor.
  - rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hm.
  move=> V hV; rewrite partial_function_total_preimage.
  have hin : measure_measurable mu (U `&` (W @^-1` V)).
    apply: measure_restrict_measurable.
    exact: (@borel_regular_open_measurable R E Leb (@euclidean_lebesgue_borel_regular R m) _ (hPre V hV)).
  have hout : measure_measurable mu ((W @^-1` V) `&` (~` U)).
    apply: (@measure_null_measurable R E mu hm).
    apply: (@measure_restrict_outside_null R E Leb hLeb U ((W @^-1` V) `&` (~` U))).
    by move=> x [_ hx].
  have e : W @^-1` V=(U `&` (W @^-1` V)) `|` ((W @^-1` V) `&` (~` U)).
    apply/seteqP; split=> x hx.
    - case: (pselect (U x))=> h; [left|right]; by split.
    by case: hx=> [hx|hx]; [exact: hx.2|exact: hx.1].
  rewrite e; exact: (@measure_measurable_union R E mu hm _ _ hin hout).
split=> //.
pose f x := NH (W x).
have hN : continuous (fun z : HT => (NH z : ST)).
  apply: (@metric_fixed_lipschitz_continuous R HT ST _ 1 ler01)=> u v.
  change (`|NH u-NH v| <= 1*NH (u-v)).
  by rewrite mul1r; exact: (@real_norm_change_bound R H NH GH u v).
have hf : M f := @measurable_total_borel_postcomposition R E HT ST mu hm W _ hW (continuous_borel_function hN).
pose K := NH (W a)+L*r+1.
have hK0 : 0 <= NH (W a)+L*r := addr_ge0 (inner_norm_nonnegative hH _) (mulr_ge0 hL (ltW hr)).
have hK : 0 < K := ltr_wpDl hK0 ltr01.
have ha : U a by rewrite /= subrr inner_norm0.
have hOn x : U x -> f x <= K.
  move=> hx.
  have hA := @inner_norm_triangle R H _ hH (W x-W a) (W a).
  rewrite subrK in hA.
  apply: le_trans hA _.
  have h1 := le_trans (hLip x a hx ha) (ler_wpM2l hL (ltW hx)).
  rewrite /K [NH (W a)+L*r]addrC.
  have h2 : L*r+NH (W a) <= L*r+NH (W a)+1 by rewrite lerDl ler01.
  exact: le_trans (lerD h1 (lexx _)) h2.
pose g x := Order.min (f x) K.
have hg : M g := @function_lattice_truncation R E _ (@total_scalar_measurable_lattice R E mu hm) K f (ltW hK) hf.
have hG x : `|g x| <= K.
  rewrite /g ger0_norm; first by rewrite ge_min lexx orbT.
  by rewrite le_min (inner_norm_nonnegative hH _) (ltW hK).
have hp : (1 <= 2 :> R) by rewrite ler1n.
have hFin := @bounded_finite_support_lp_norm R E mu hm 2 K setT g hp hK
  (@measure_measurable_whole R E mu hm) hFinite hg (fun x h => False_rect _ (h Logic.I)) hG.
have hgL : L2 g.
  split; first by rewrite lee_fin.
  split=> //; split; first exact: hFin.
  exact: (@finite_lp_norm_countably_measurable R E R^o (fun t : R^o => `|t|) (scalar_absolute_value_norm R)
    mu hm 2 (total_scalar_function g) hp hg hFin).
have hAE : measure_almost_equal mu (total_scalar_function g) (total_scalar_function f).
  apply: (@measure_almost_everywhere_mono R E mu hm U _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
  exists (f x); split=> //.
  change (g x=f x); by rewrite /g min_l ?hOn.
apply: (@total_scalar_lp_finite_equivalence R E mu hm 2 f).2.
exact: (@measure_lp_function_almost_equal R E R^o (fun t : R^o => `|t|) (scalar_absolute_value_norm R)
  mu hm 2 _ _ ((@total_scalar_lp_finite_equivalence R E mu hm 2 g).1 hgL) hAE).
Qed.
End ComparisonGradientField.
