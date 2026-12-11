(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    Bound the localised pullback and its product-rule gradient
    in quadratic mean on the whole half-space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP NormClassOneUP
  NormHigherCurveDerivativeUP CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic EllipticL2SquaredIntegral
  RestrictedTotalLone TotalScalarCutoff VectorDaniellPairingMeasurability RadialHolderExtensionPolar.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz BoundaryChartEnergyIntegral
  BoundaryPrincipalEnergy BoundarySingleCutoffLimit.
From Giusti2003 Require Import BoundaryCutoffFieldMoment BoundaryChartPullbackMoment BoundaryChartGradientField
  BoundaryLocalisedFieldMeasurability BoundaryMeasurableScalarProduct.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartLocalisedMoment.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation YT := (inner_metric_space hY).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation ball := [set x : E | `|x| < r].
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation D := (@current_map_differential R n.+1 n.+1 strip chart).
Variable K : set E.
Hypotheses (hKM : measure_measurable Leb K) (hK : forall x, K x -> `|x| < r/2)
  (hStrip : small `<=` strip).
Local Notation P := (half `&` K).
Local Notation mu := (measure_restrict Leb P).
Local Notation nu := (measure_restrict Leb ball).
Local Notation lambda := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure hLeb P).
Local Notation hl := (measure_restrict_is_measure hLeb half).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma T f := (is_measure_measurable_function gamma (partial_function_total (f : E -> T))).
Local Notation SqH F := (fun x => (NH (F x))^+2).
Local Notation SqY F := (fun x => (NY (F x))^+2).
Local Notation Push F := (@giusti_8_5_chart_gradient R n k r D F).
Local Notation c := (Num.sqrt (n.+1)%:R*3 : R).
Local Notation B0 := ((n.+1)%:R*c^+2).
Variable chi : X -> R^o.
Variable J : X -> Hom X R^o.
Variable L : R.
Hypotheses (hChi : is_norm_class_one_field NX NS setT chi J)
  (hL : 0 <= L) (hChiB : forall x, `|chi x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y)
  (hOff : forall x, ~ K x -> chi x = 0 /\ J x = 0).
Local Notation U u := (fun x => u (chart x)).
Local Notation Z u := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (U u x)) (J x)).
Local Notation C u := (fun x => chi x*:U u x).
Local Notation G u F := (@giusti_10_1_cutoff_gradient R E H chi (Push F) (Z u)).

Local Lemma giusti_10_3_localised_integral_from_patch (f : E -> R) a :
  (forall x, ~ K x -> f x=0) -> I mu f a -> I lambda f a.
Proof.
move=> hZero hi.
have hMeas := @measure_restrict_measurable R E Leb half K hKM.
have e : measure_restrict lambda K = mu.
  by apply: funext=> S; rewrite /measure_restrict setIA.
have h := (@restricted_real_integral_cutoff_iff R E lambda hl K f a%:E hMeas).1
  (eq_ind_r (fun m => I m f a) hi e).
have eCut : total_scalar_cutoff K f = f.
  apply: funext=> x; case: (pselect (K x))=> hx.
  - by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off // hZero.
by rewrite eCut in h.
Qed.

Theorem giusti_10_3_chart_localised_moment (u : E -> YT) (F : E -> HT) a b :
  M nu YT u -> I nu (SqY u) a -> M nu HT F -> I nu (SqH F) b ->
  M lambda YT (C u) /\ M lambda HT (G u F) /\
  exists p q, I lambda (SqY (C u)) p /\ 0 <= p <= a /\
    I lambda (SqH (G u F)) q /\ 0 <= q <= 2*(B0*b+L^+2*a).
Proof.
move=> hu ha hF hb.
have [hU [a' [ha' /andP[_ haB]]]] :=
  @giusti_8_5_chart_pullback_square_moment R n r hr K hKM hK Y dotY hY u a hu ha.
have [hG [b' [hb' /andP[_ hbB]]]] :=
  @giusti_8_5_chart_gradient_field_moment R n k r hr K hKM hK hStrip F b hF hb.
have [hCM [hGM [p [q [hp [/andP[hp0 hpB] [hq /andP[hq0 hqB]]]]]]]] :=
  @giusti_10_1_cutoff_field_square_moment R n.+1 k P chi J hChi (U u) (Push F)
    L hL hChiB hJ a' b' hU ha' hG hb'.
have eOff x (hx : ~ K x) : Z u x = 0.
  apply: hom_ext=> y.
  rewrite (@hOff x hx).2 hom_compE !hom_zeroE /scalar_coefficient_linear_map /=.
  by rewrite scale0r.
have hCoff x (hx : ~ K x) : C u x = 0 by rewrite (@hOff x hx).1 scale0r.
have hGoff x (hx : ~ K x) : G u F x = 0.
  by rewrite /giusti_10_1_cutoff_gradient (@hOff x hx).1 scale0r eOff // add0r.
have hd : measure_restrict lambda K = mu.
  by apply: funext=> S; rewrite /measure_restrict setIA.
have hMeasK := @measure_restrict_measurable R E Leb half K hKM.
split.
- apply: (@giusti_10_3_supported_field_measurable R E Y dotY hY lambda hl K (C u))=> //.
  by rewrite hd.
split.
- apply: (@giusti_10_3_supported_field_measurable R E H dotH hH lambda hl K (G u F))=> //.
  by rewrite hd.
exists p,q; split.
- apply: (@giusti_10_3_localised_integral_from_patch _ _ _ hp)=> x hx.
  by rewrite hCoff // inner_norm0 expr0n.
split; first by rewrite hp0 (le_trans hpB haB).
split.
- apply: (@giusti_10_3_localised_integral_from_patch _ _ _ hq)=> x hx.
  by rewrite hGoff // inner_norm0 expr0n.
rewrite hq0.
apply: le_trans hqB _.
apply: (@ler_wpM2l R 2 (ler0n R 2)).
exact: lerD hbB (@ler_wpM2l R (L^+2) (sqr_ge0 _) _ _ haB).
Qed.
End BoundaryChartLocalisedMoment.
