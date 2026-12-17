(** Federer (1969), 4.5.15, p. 510, for 1 < p < n.
    Apply the sharp first-power inequality of 4.5.9(31) to
    the compact power of the smooth function. The derivative
    gives the two factors in Hölder's inequality and the
    cancellation retains Federer's coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom Bilinear RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormRegularity NormClassOneUP FiniteCoordinates EuclideanOneCoordinate EuclideanRectangularAdjoint
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanLebesgueRegularity EuclideanBallVolume
  InnerOwnNormTopology HomeomorphismUP
  NormMetricContinuity NormPowerScalar ScalarNormExtendedEmbedding RealMetricBackground
  BorelRegularMeasureUP TopologicalBorel ContinuousBorelPreimages
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  SummableRealFunctionUP SummableRealArithmetic RadialHolderExtensionPolar
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages PartialZeroExtension
  MeasurableFunctionUP TotalScalarLpUP SmoothCompactSet
  RealPower RealPowerContinuity SignedRealPower
  SubgraphSmoothRegularLevels SubgraphSmoothSobolevData SubgraphPositiveSobolev
  SubgraphAbsolutePowerEuclidean SubgraphPowerRegularLevels
  SubgraphSobolevPowerExponents SubgraphSobolevPowerCancellation SubgraphSobolevHolder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphSmoothSubcritical.
Variable R : realType.
Variable k : nat.
Local Notation n := (k.+2).
Local Notation X j := (R_n R j).
Local Notation h j := (@euclidean_inner_productP R j).
Local Notation N j := (inner_norm (h j)).
Local Notation hN j := (inner_norm_real_norm (h j)).
Local Notation XT j := (real_norm_metric_space (hN j)).
Local Notation IT j := (inner_metric_space (h j)).
Local Notation Full := (@setT (X n)).
Local Notation d := (n%:R:R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation hNr := (@scalar_absolute_value_norm R).
Local Notation e := (@euclidean_one_embed R).
Local Notation s := (@euclidean_one_project R).
Local Notation beta := (d/(d-1)).
Local Notation alpha := (@euclidean_unit_ball_volume R n).
Local Notation c := ((d * real_power alpha d^-1)^-1).
Local Notation hIHB := (@inner_own_norm_homeomorphism R (X n) _ (h n)).
Variable p : R.
Hypotheses (hp : 1<p) (hpn : p<d).
Local Notation eta := (d * p / (d-p)).
Local Notation theta := (eta/beta).
Local Notation q := (p/(p-1)).
Local Notation coeff := (real_power alpha (-d^-1) * p * (d-1) / (d * (d-p))).
Variables (f : X n -> X 1) (D : X n -> Hom (X n) (X 1)).
Hypotheses (hF : norm_class (hN n) (hN 1) Full f n)
  (hDf : is_norm_class_one_field (N n) (N 1) Full f D).
Variable K : smooth_compact_set (hN n) Full.
Hypothesis hOff : forall x, ~smooth_compact_carrier K x -> f x=0.
Local Notation f0 x := (s (f x)).
Local Notation v x := (`|f0 x|).
Local Notation a x := (real_power (v x) (theta-1)).
Local Notation g x := (N n (euclidean_rectangular_adjoint (D x) (@coordinate_basis R 1 ord0))).
Local Notation F x := (@subgraph_euclidean_absolute_power R theta (f x)).
Local Notation Dh x := (theta * signed_real_power (theta-1) (f0 x) *: D x).
Local Notation gH x := (N n (euclidean_rectangular_adjoint (Dh x) (@coordinate_basis R 1 ord0))).

Local Lemma subgraph_smooth_scalar_measurable (u : X n -> R) :
  continuous (u : XT n -> real_line_metric R) ->
  is_measure_measurable_function Leb (total_scalar_function u).
Proof.
move=> hC.
have hN' : continuous (fun x : IT n => (u x : real_norm_metric_space hNr)).
  have hi : continuous (fun x : IT n => (x : XT n)) := homeomorphism_continuous hIHB.
  have hc : continuous (fun x : IT n => (u x : real_line_metric R)).
    move=> x.
    exact (@continuous_comp (IT n) (XT n) (real_line_metric R) (fun y => y) u x (@hi x) (@hC x)).
  move=> x.
  exact (@continuous_comp (IT n) (real_line_metric R) (real_norm_metric_space hNr)
    u (fun y => y) x (@hc x) (@real_scalar_norm_identity_continuous R (u x))).
split; first by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hLeb.
move=> U hU; rewrite partial_function_total_preimage.
exact: (euclidean_borel_measurable (continuous_borel_preimage hN' (open_borel_set hU))).
Qed.

(** Source for [federer_4_5_15_smooth_subcritical]: the two
    inequalities and final cancellation on p. 510. *)
Theorem federer_4_5_15_smooth_subcritical G :
  is_measure_integral Leb (real_total_integrand (fun x => real_power (g x) p)) G%:E ->
  exists I : R, 0 <= I /\
    is_measure_integral Leb (real_total_integrand (fun x => real_power (v x) eta)) I%:E /\
    real_power I eta^-1 <= coeff * real_power G p^-1.
Proof.
move=> hG.
have [hb [he [ht [hq [hpq [eT [eQ _]]]]]]] := @subgraph_sobolev_power_exponents R d p hp hpn.
have htheta : 0<theta := lt_trans ltr01 ht.
have ht' : 0<theta-1 by rewrite subr_gt0.
have hG0 : 0<=G.
  by have h := @total_integral_nonnegative R (XT n) Leb _ G%:E hLeb
    (fun x => real_power_nonnegative (g x) p) hG; rewrite lee_fin in h.
have [hLip [hC [hGC hGoff]]] := @subgraph_smooth_sobolev_data R n f D hDf K hOff.
have hsC : continuous (fun x : XT n => (f0 x : real_line_metric R)).
  have hi : continuous (fun x : XT n => (x : IT n)) := homeomorphism_inverse_continuous hIHB.
  move=> x.
  exact (@continuous_comp (XT n) (IT n) (real_line_metric R)
    (fun z => z) (fun z => f0 z) x (@hi x) (@hC x)).
have hAbsC : continuous (fun x : XT n => (v x : real_line_metric R)).
  have hsC' : continuous (fun x : XT n => (f0 x : real_norm_metric_space hNr)).
    move=> x.
    exact (@continuous_comp (XT n) (real_line_metric R) (real_norm_metric_space hNr)
      (fun z => f0 z) (fun z => z) x (@hsC x) (@real_scalar_norm_identity_continuous R (f0 x))).
  move=> x.
  exact (@continuous_comp (XT n) (real_norm_metric_space hNr) (real_line_metric R)
    (fun z => f0 z) (fun t => `|t|) x (@hsC' x)
    (@real_norm_metric_norm_continuous R R^o (fun a : R^o => `|a|) hNr (f0 x))).
have hIntC := @real_power_continuous_comp R (XT n) (fun x => v x) eta hAbsC
  (fun x => normr_ge0 (f0 x)) he.
have h0 : s (0 : X 1) = 0 by rewrite /euclidean_one_project ffunE.
have he0 : e 0 = (0 : X 1) by apply/ffunP=> i; rewrite /euclidean_one_embed !ffunE.
have hIntOff x : ~smooth_compact_carrier K x -> real_power (v x) eta = 0.
  move=> hx; by rewrite (@hOff x hx) h0 normr0 real_power_zero_base ?gt_eqF.
have [I hI] := @subgraph_compact_scalar_integral R n K _ hIntC hIntOff.
have hI0 : 0<=I.
  by have h := @total_integral_nonnegative R (XT n) Leb _ I%:E hLeb
    (fun x => real_power_nonnegative (v x) eta) hI; rewrite lee_fin in h.
have hAC := @real_power_continuous_comp R (XT n) (fun x => v x) (theta-1) hAbsC
  (fun x => normr_ge0 (f0 x)) ht'.
have hAI : is_measure_integral Leb (real_total_integrand (fun x => real_power (a x) q)) I%:E.
  apply: (measure_integral_graph_equivalent _ hI)=> x z.
  by rewrite !real_total_integrand_graph
    (@real_power_positive_iterate R (v x) (theta-1) q (normr_ge0 _) ht' (lt_trans ltr01 hq)) eQ.
have [A [hA0 [hA hBound]]] := @subgraph_sobolev_holder R (XT n) Leb hLeb p q (fun x => g x) (fun x => a x)
  G I (ltW hp) (ltW hq) hpq (fun x => inner_norm_nonnegative (h n) _) (fun x => real_power_nonnegative _ _)
  (subgraph_smooth_scalar_measurable hGC) (subgraph_smooth_scalar_measurable hAC) hG hAI.
have hFD := @subgraph_euclidean_absolute_power_class R theta ht n f D hDf.
have hFO x : ~smooth_compact_carrier K x -> F x=0.
  move=> hx; by rewrite /subgraph_euclidean_absolute_power (@hOff x hx) h0 normr0 real_power_zero_base ?gt_eqF ?he0.
have [hFL [hFC _]] := @subgraph_smooth_sobolev_data R n _ _ hFD K hFO.
have hReg0 := @subgraph_smooth_regular_levels R n (ltn0Sn k.+1) f D hF hDf.
have hReg := @subgraph_euclidean_power_regular_levels R theta n f D ht hReg0.
have eF x : s (F x) = real_power (v x) theta by rewrite /subgraph_euclidean_absolute_power euclidean_one_embedK.
have eU x : Num.max (s (F x)) 0 = real_power (v x) theta.
  by rewrite eF max_l ?real_power_nonnegative.
have eGrad x : gH x = theta * (g x * a x).
  rewrite (linZ (@euclidean_rectangular_adjoint_linear R n 1)) hom_scaleE
    (real_seminorm_scale (hN n).1) normrM (gtr0_norm htheta) signed_real_power_absolute //.
  by ring.
have hJ : is_measure_integral Leb
    (real_total_integrand (fun x => real_power (Num.max (s (F x)) 0) beta)) I%:E.
  apply: (measure_integral_graph_equivalent _ hI)=> x z.
  by rewrite !real_total_integrand_graph eU
    (@real_power_positive_iterate R (v x) theta beta (normr_ge0 _) htheta (lt_trans ltr01 hb)) eT.
have hB := @real_total_integral_scale R (XT n) Leb hLeb _ A theta hA.
have hBf : is_measure_subset_integral Leb [set x | 0<s (F x)]
    (real_total_integrand (fun x => gH x)) (theta*A)%:E.
  apply: (measure_integral_graph_equivalent _ hB)=> x z.
  rewrite real_total_integrand_graph partial_function_zero_extension_graph real_total_integrand_graph.
  case: (pselect (0<s (F x)))=> hx.
  - by rewrite eGrad; split=> [hy|[[hMem hy]|[hOut hy]]]; [left; split|exact hy|case: hOut].
  - have hZero : v x = 0.
      case: (eqVneq (v x) 0)=> // hv.
      have hv0 : 0<v x by rewrite normr_gt0; move: hv; rewrite normr_eq0.
      exfalso; apply: hx; rewrite eF; exact: real_power_strictly_positive.
    rewrite hZero real_power_zero_base ?gt_eqF // !mulr0.
    by split=> [hz|[[hMem hz]|[hOut hz]]]; [right; split|case: (hx hMem)|exact (esym hz)].
have hK : @compact (IT n) (smooth_compact_carrier K).
  have h := continuous_compact (continuous_subspaceT (homeomorphism_inverse_continuous hIHB))
    (smooth_compact_is_compact K).
  by rewrite image_id in h.
have hPos := @subgraph_positive_sobolev_estimate R k _ _ hFL hFC hFD
  (smooth_compact_carrier K) hK hFO hReg I (theta*A) hI0 (mulr_ge0 (ltW htheta) hA0) hJ hBf.
have hAlpha : 0<alpha := (@euclidean_unit_ball_volumeE R n).2.
have hd0 : 0<d := lt_trans ltr01 (lt_trans hp hpn).
have hc0 : 0<=c by rewrite invr_ge0 mulr_ge0 ?real_power_nonnegative ?ltW.
have hMid : real_power I beta^-1 <= c*theta * real_power I q^-1 * real_power G p^-1.
  apply: le_trans hPos _.
  rewrite [c*(theta*A)]mulrA -[c*theta * real_power I q^-1 * real_power G p^-1]mulrA.
  rewrite [real_power I q^-1 * real_power G p^-1]mulrC.
  exact: (ler_wpM2l (mulr_ge0 hc0 (ltW htheta)) hBound).
have hS := @subgraph_sobolev_power_cancellation R d p (c*theta) I G hp hpn
  (mulr_ge0 hc0 (ltW htheta)) hI0 hG0 hMid.
have eC : c*theta = coeff.
  have h := @subgraph_sobolev_sharp_coefficient R d p alpha hp hpn.
  rewrite invfM -(@real_power_negative_exponent R alpha d^-1 hAlpha).
  exact h.
exists I; split=> //; split=> //.
by rewrite -eC.
Qed.
End SubgraphSmoothSubcritical.
