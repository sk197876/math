(** MK2, Lemma 6.11, p. 18. Extend the coefficient by the
    Laplacian off the ball. Continuity and positive measure
    of open subsets give the pointwise smallness used in the
    Dirichlet estimates. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology
  num_normedtype pseudometric_normed_Zmodule normed_module ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom EllipticSystemForms EllipticSymbolOperator SymmetricForms SymmetricOperatorNorm
  SymmetricOperatorNormUP MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MetricClosedBalls EuclideanOpenPositiveMass RealMetricBackground TopologicalBorel BorelFunctionUP
  BorelFamilyBasic BorelFunctionBasic EllipticCoefficientContinuity.
From Giusti2003 Require Import BoundaryCoefficientMeasurability.
From MK2 Require Import Ellipticity CoefficientPath.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletCoefficientRepresentative.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation b0 := (@mk2_6_5_laplacian_form R m k).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Variable U : set E.
Hypothesis hU : open U.
Local Notation mu := (measure_restrict Leb U).

Local Lemma open_lipschitz_preimage (f : E -> RT) (L : R) (V : set RT) :
  0 <= L -> open V -> (forall x y, U x -> U y -> `|f x-f y| <= L*NX (x-y)) ->
  open (U `&` (f @^-1` V)).
Proof.
move=> hL hV hf; rewrite openE=> x [hx hfx].
have [r hr hR] := (proj1 (metricType_numDomainType.nbhs_mdistP x U)) (open_nbhs_nbhs (conj hU hx)).
have [s hs hS] := (proj1 (metricType_numDomainType.nbhs_mdistP (f x) V)) (open_nbhs_nbhs (conj hV hfx)).
have hC : 0 < 1+L := ltr_wpDr hL ltr01.
pose rho : R := Order.min r (s/(1+L)).
have hRhoR : rho <= r by rewrite /rho ge_min lexx.
have hRhoS : rho <= s/(1+L) by rewrite /rho ge_min lexx orbT.
apply: (proj2 (metricType_numDomainType.nbhs_mdistP x _)).
exists rho; first by change (0 < rho); rewrite /rho lt_min hr divr_gt0.
move=> y hy.
have hyR : U y := hR y (lt_le_trans hy hRhoR).
split=> //; apply: hS.
change (`|f x-f y| < s).
apply: le_lt_trans (hf x y hx hyR) _.
have h0 := @ler_wpM2r R (NX (x-y)) (inner_norm_nonnegative hX _) L (1+L) ltac:(by rewrite addrC lerDl ler01).
apply: le_lt_trans h0 _.
rewrite mulrC -ltr_pdivlMr //; apply: lt_le_trans _ hRhoS.
exact: hy.
Qed.

Local Lemma bounded_on_open_of_almost (f : E -> RT) (L eps : R) :
  0 <= L -> (forall x y, U x -> U y -> `|f x-f y| <= L*NX (x-y)) ->
  measure_almost_everywhere mu [set x | `|f x| <= eps] ->
  forall x, U x -> `|f x| <= eps.
Proof.
move=> hL hf hAE x hx.
rewrite leNgt; apply/negP=> hBad'.
pose V := [set y : RT | eps < `|y| ].
have hV : open V.
  rewrite openE=> a ha.
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP a _)).
  exists (`|a| - eps); first by change (0 < `|a| - eps); rewrite subr_gt0; exact: ha.
  move=> b hb.
  have hDist : `|a-b| < `|a| - eps := hb.
  have h := ler_normD (a-b) b; rewrite subrK in h.
  change (eps < `|b|).
  have h1 : eps + `|a-b| < `|a|.
    by move: hDist; rewrite ltrBrDl.
  rewrite -(ltrD2r `|a-b|) [X in _ < X]addrC.
  exact: lt_le_trans h1 h.
pose W := U `&` (f @^-1` V).
have hW : open W := open_lipschitz_preimage hL hV hf.
have hxW : W x := conj hx hBad'.
have hPos := @euclidean_open_positive_mass R m W x hW hxW.
have hSub : W `<=` U `&` (~` [set z : E | `|f z| <= eps]).
  move=> z [hzU hzV]; split=> // hz.
  by move: (lt_le_trans hzV hz); rewrite ltxx.
have hNull := @measure_mono R E Leb hLeb _ _ hSub.
have hz : Leb (U `&` (~` [set z : E | `|f z| <= eps])) = 0.
  by move: hAE; rewrite /measure_almost_everywhere /measure_restrict setIC.
rewrite hz in hNull.
by move: (lt_le_trans hPos hNull); rewrite ltxx.
Qed.

Theorem mk2_6_11_pointwise_coefficient_smallness (a : X -> A) Lam eps :
  0 <= Lam ->
  (forall x y, U x -> U y -> (op (a x-a y)%R <= (Lam*NX (x-y))%:E)%E) ->
  measure_almost_everywhere mu [set x | (op (a x-b0)%R <= eps%:E)%E] ->
  forall x, U x -> (op (a x-b0)%R <= eps%:E)%E.
Proof.
move=> hL hLip hAE x hx.
apply: symmetric_operator_norm_least=> v hv; rewrite lee_fin.
pose f y : RT := (a y-b0)%R v.
have hF y z : U y -> U z -> `|f y-f z| <= Lam*NX (y-z).
  move=> hy hz.
  have h := le_trans (@symmetric_operator_norm_upper R H R^o NH GH.1 (fun t : R^o => `|t|) 2 (a y-a z) v hv) (hLip y z hy hz).
  rewrite lee_fin in h.
  have e : f y-f z = (a y-a z)%R v.
    change ((a y v-b0 v)-(a z v-b0 v)=a y v-a z v).
    ring.
  by rewrite e.
have hFb : measure_almost_everywhere mu [set y | `|f y| <= eps].
  apply: (@measure_almost_everywhere_mono R E mu (measure_restrict_is_measure hLeb U) _ _ _ hAE)=> y hy.
  have h := le_trans (@symmetric_operator_norm_upper R H R^o NH GH.1 (fun t : R^o => `|t|) 2 (a y-b0) v hv) hy.
  by move: h; rewrite lee_fin.
exact: (@bounded_on_open_of_almost f Lam eps hL hF hFb x hx).
Qed.
Theorem mk2_6_11_borel_coefficient_path (a : X -> A) Lam K :
  @open (real_norm_metric_space (inner_norm_real_norm hX)) U ->
  0 <= Lam -> 0 <= K ->
  (forall x, U x -> (op (a x) <= K%:E)%E) ->
  (forall x y, U x -> U y -> (op (a x-a y)%R <= (Lam*NX (x-y))%:E)%E) ->
  exists a0 : X -> A, (forall x, U x -> a0 x=a x) /\
    forall t v w, is_borel_function (fun x : E =>
      (elliptic_form_value (@mk2_6_11_path_coefficient R m k a0 t x) v w : RT)).
Proof.
move=> hOpen hLam hK hA hLip.
have hC : is_elliptic_coefficient_continuous NX GH U a.
  move=> x hx eps he.
  have hL : 0 < Lam+1 := ltr_wpDl hLam ltr01.
  exists (eps/(Lam+1)); split; first by rewrite divr_gt0.
  move=> y hy hY.
  apply: le_lt_trans (hLip y x hy hx) _.
  rewrite lte_fin.
  have hLL : Lam <= Lam+1 by rewrite lerDl ler01.
  have h0 := @ler_wpM2r R (NX (y-x)) (inner_norm_nonnegative hX _) Lam (Lam+1) hLL.
  apply: le_lt_trans h0 _.
  rewrite mulrC -ltr_pdivlMr //.
have [a0 [hOn [_ hB]]] := @giusti_10_3_chart_coefficient_extension R m k U a b0 K hOpen hK hA hC.
exists a0; split=> // t v w.
pose c := elliptic_form_value b0 v w.
pose affine (y : RT) : RT := c+t*(y-c).
have hc : continuous affine.
  change (continuous (fun y : R^o => c+t*(y-c))).
  move=> y; apply: cvgD; first exact: cvg_cst.
  apply: cvgM; first exact: cvg_cst.
  apply: cvgB; [exact: cvg_id|exact: cvg_cst].
have h := borel_function_composition (hB v w) (continuous_borel_function hc).
have e : (fun x : E => (elliptic_form_value (@mk2_6_11_path_coefficient R m k a0 t x) v w : RT)) =
    (fun x : E => affine (elliptic_form_value (a0 x) v w)).
  apply: funext=> x.
  rewrite /affine /c /mk2_6_11_path_coefficient /elliptic_form_value sform_addE sform_scaleE.
  by [].
by rewrite e.
Qed.
End DirichletCoefficientRepresentative.
