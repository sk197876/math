(** Federer (1969), 4.5.9(31), pp. 504–505. Apply the
    boundary isoperimetric estimate to the positive superlevels,
    then integrate their masses by coarea. This is the sharp
    estimate applied to the power of the function in 4.5.15,
    p. 510. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology normedtype ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  RealMetricBackground NormClassOneUP NormRegularity EuclideanOneCoordinate
  EuclideanRectangularAdjoint FiniteCoordinates EuclideanCoordinateTopology TopologicalProductMaps
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanLebesgueRegularity EuclideanLebesgueHaar EuclideanBallVolume
  LipschitzUP BorelRegularMeasureUP TopologicalBorel
  LebesgueScalarMeasure MeasureUP MeasureBasic MeasureSplit MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralComparison MeasureSubsetIntegral
  MeasureIntegralAlmostEquality CovariantMeasureOpenMeasurability
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP
  HausdorffMeasure TotalScalarLpUP RealPower RealPowerContinuity CountablyMeasurableUP
  MeasurableFiniteRealParts ContinuousRealIntegrandMeasurable MeasurableFunctionUP PartialFunctionPreimages
  NormPowerScalar ContinuousBorelPreimages
  SubgraphRegularLevelIsoperimetric SubgraphPositiveLevelCoarea
  SubgraphSuperlevelWeights SubgraphSuperlevelSobolev.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphPositiveSobolev.
Variable R : realType.
Variable k : nat.
Local Notation n := (k.+2).
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation Y i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation Full := (@setT (X n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hL := (@euclidean_lebesgue_is_measure R n).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hLs := (@lebesgue_scalar_is_measure R).
Local Notation H := (@hausdorff_measure R (Y n) k.+1).
Local Notation e := (@euclidean_one_embed R).
Local Notation s := (@euclidean_one_project R).
Local Notation d := (n%:R:R).
Local Notation q := (d/(d-1)).
Local Notation alpha := (@euclidean_unit_ball_volume R n).
Local Notation c := ((d * real_power alpha d^-1)^-1).
Variables (f : X n -> X 1) (D : X n -> Hom (X n) (X 1)).
Hypotheses (hF : @is_metric_lipschitz R (Y n) (Y 1) Full f)
  (hC : continuous (fun x : Y n => (s (f x) : real_line_metric R)))
  (hDf : @is_norm_class_one_field R (X n) (X 1) (N n) (N 1) Full f D).
Variable K : set (Y n).
Hypotheses (hK : compact K) (hOff : forall x, ~K x -> f x=0).
Hypothesis hReg : measure_almost_everywhere L [set t | forall x, f x=e t -> forall z, exists v, D x v=z].
Local Notation u x := (Num.max (s (f x)) 0).
Local Notation v x := (real_power (u x) (q-1)).
Local Notation Grad x := (N n (euclidean_rectangular_adjoint (D x) (@coordinate_basis R 1 ord0))).
Local Notation Layer t := [set x : Y n | 0<t /\ t<u x].
Local Notation Pos := [set x : Y n | 0<s (f x)].
Local Definition positive_level_perimeter (t : R) :=
  if 0 < t then H [set x : Y n | f x = e t] else 0%E.
Local Notation Perim := positive_level_perimeter.
Local Notation perim t := (fine (Perim t)).

Local Lemma subgraph_sobolev_exponents :
  1<=d /\ 1<q /\ d^-1+q^-1 = 1 /\ q^-1 = k.+1%:R/d.
Proof.
have hd0 : 0<d by rewrite ltr0Sn.
have hd1 : 1<d by change ((1%:R:R)<n%:R); rewrite ltr_nat.
have hD : 0<d-1 by rewrite subr_gt0.
have hQ : 1<q by rewrite /q ltr_pdivlMr ?mul1r // ltrBlDr ltrDl ltr01.
have h : d-1=(k.+1%:R:R) by rewrite -natr1 addrK.
split; first exact: ltW hd1.
split; first exact hQ.
split.
- rewrite /q invf_div.
  by rewrite -{1}(mul1r d^-1) -mulrDl addrC subrK mulfV ?gt_eqF.
- by rewrite invf_div h.
Qed.

(** Source for [subgraph_positive_sobolev_estimate]: the
    sharp positive-part estimate from Federer 4.5.9(31),
    pp. 504–505, expressed on the actual integrals. *)
Theorem subgraph_positive_sobolev_estimate I G :
  0<=I -> 0<=G ->
  is_measure_integral Leb (real_total_integrand (fun x => real_power (u x) q)) I%:E ->
  is_measure_subset_integral Leb Pos (real_total_integrand (fun x => Grad x)) G%:E ->
  real_power I q^-1 <= c*G.
Proof.
move=> hI0 hG0 hI hG.
have [hd [hq [hpq eInv]]] := subgraph_sobolev_exponents.
have hU0 x : 0<=u x by rewrite le_max lexx orbT.
have hU : continuous (fun x : Y n => (u x : real_line_metric R)).
  move=> x.
  exact (@continuous_comp (Y n) (real_line_metric R) (real_line_metric R)
    (fun z => s (f z)) (fun t => Num.max t 0) x
    (@hC x) (@finite_real_positive_part_continuous R (s (f x)))).
have hVR : continuous (fun x : Y n => (v x : real_line_metric R)).
  have hq' : 0<q-1 by rewrite subr_gt0.
  exact: (@real_power_continuous_comp R (Y n) (fun x=>u x) (q-1) hU hU0 hq').
have hVM : @is_measure_measurable_function R (Y n)
    (real_norm_metric_space (@scalar_absolute_value_norm R)) Leb (total_scalar_function (fun x => v x)).
  have hvC : continuous (fun x : Y n => (v x : real_norm_metric_space (@scalar_absolute_value_norm R))).
    move=> x.
    exact: (@continuous_comp (Y n) (real_line_metric R) (real_norm_metric_space (@scalar_absolute_value_norm R))
      (fun z => v z) (fun t => t) x (@hVR x) (@real_scalar_norm_identity_continuous R (v x))).
  split; first by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hL.
  move=> U hU'; rewrite partial_function_total_preimage.
  exact: (euclidean_borel_measurable (continuous_borel_preimage hvC (open_borel_set hU'))).
have hVN := @subgraph_superlevel_weight_norm R (Y n) Leb hL d q I (fun x => u x)
  hd hq hpq hU0 hI hVM.
have [U hUBase] := @euclidean_countable_open_base R n.
have hMeas := @subgraph_superlevel_integrand_measurable R (Y n) Leb hL
  (@euclidean_lebesgue_borel_regular R n) U hUBase (@euclidean_lebesgue_countably_measurable R n)
  (fun x=>u x) q hU hU0 hq.
have eL t : 0<t -> Layer t = [set x : Y n | t<s (f x)].
  move=> ht; apply/seteqP; split=> x.
  - have hZero : (t < 0) = false by rewrite ltNge (ltW ht).
    by move=> [_ h]; move: h; rewrite lt_max hZero orbF.
  - by move=> h; split=> //; rewrite lt_max h.
have hSets t : measure_measurable Leb (Layer t) /\ (Leb (Layer t)< +oo)%E.
  case: (pselect (0<t))=> ht; last first.
    have e0 : Layer t=set0.
      apply/seteqP; split=> x; last by move=> [].
      by move=> [h _]; case: (ht h).
    by rewrite e0 (measure_empty hL); split; [exact: measure_measurable_empty hL|exact: ltry].
  have hO := @real_strict_upper_level_open R (Y n) _ t hU.
  have eU : Layer t=[set x : Y n | t<u x] by apply/seteqP; split=> x; [by move=> [_]|by move=> hx; split].
  split; first by rewrite eU; exact: (borel_regular_open_measurable (@euclidean_lebesgue_borel_regular R n) hO).
  have hSub : Layer t `<=` K.
    rewrite eL //; move=> x hx; apply: contrapT=> hOut.
    have e0 : s (0 : X 1)=0 by rewrite /euclidean_one_project ffunE.
    change (is_true (t<s (f x))) in hx.
    by move: hx; rewrite (@hOff x hOut) e0 ltNge (ltW ht).
  exact: (le_lt_trans (@measure_mono R (Y n) Leb hL _ _ hSub) (@euclidean_compact_finite R n K hK)).
have hArea0 := @subgraph_positive_level_coarea R k f D hF hDf hC G%:E hG.
have hAlpha : 0<alpha := (@euclidean_unit_ball_volumeE R n).2.
have hc0 : 0<d * real_power alpha d^-1.
  exact: (mulr_gt0 (lt_le_trans ltr01 hd) (real_power_strictly_positive _ hAlpha)).
have hc : 0<=c by rewrite invr_ge0 (ltW hc0).
have hGeom : measure_almost_everywhere L [set t |
    (Perim t \is a fin_num)%E /\ real_power (fine (Leb (Layer t))) q^-1<=c*perim t].
  apply: (measure_almost_everywhere_mono hLs _ hReg)=> t hRegT.
  change ((Perim t \is a fin_num)%E /\
    real_power (fine (Leb (Layer t))) q^-1<=c*perim t).
  case: (pselect (0<t))=> ht0.
  - rewrite eInv (eL t ht0) /positive_level_perimeter ht0.
    have hClass : norm_class (hN n) (hN 1) Full f 1%N.
      exact: ((@norm_class_firstP R (X n) (X 1) (N n) (N 1) (hN n) (hN 1) Full f).2
        (ex_intro _ D hDf)).
    have hOne := @subgraph_regular_level_isoperimetric R k f D hClass hDf hC K hK hOff t ht0 hRegT.
    have hF0 : (H [set x : Y n | f x=e t] \is a fin_num)%E.
      rewrite (ge0_fin_numE (measure_nonnegative (@hausdorff_measure_is_measure R (Y n) k.+1) _)).
      exact hOne.1.
    split; first exact hF0.
    have hQ := hOne.2.
    rewrite -[H _](fineK hF0) lee_fin in hQ.
    by rewrite -(ler_pM2l hc0) mulrA mulfV ?mul1r ?gt_eqF.
  - have htF : (0<t) = false := negbTE (introT negP ht0).
    have eNull : Layer t=set0.
      apply/seteqP; split=> x; last by move=> [].
      by move=> [h _]; case: (ht0 h).
    have hq0 : q^-1 != 0 by rewrite invr_eq0 (gt_eqF (lt_trans ltr01 hq)).
    by rewrite eNull /positive_level_perimeter htF
      (measure_empty hL) fine0 (real_power_zero_base hq0) mulr0 lexx.
have hArea : is_measure_integral L (real_total_integrand (fun t => perim t)) G%:E.
  apply: (measure_integral_almost_equal hLs hArea0).
  apply: (measure_almost_everywhere_mono hLs _ hGeom)=> t [hFin _].
  exists (Perim t); split; first reflexivity.
  by rewrite real_total_integrand_graph (fineK hFin).
have hIso : measure_almost_everywhere L [set t | real_power (fine (Leb (Layer t))) q^-1<=c*perim t].
  apply: (measure_almost_everywhere_mono hLs _ hGeom)=> t hG'.
  exact hG'.2.
exact: (@subgraph_superlevel_sobolev R (Y n) Leb hL q d hq hd hpq (fun x => u x) hU0
  hMeas hSets I G c hI0 hG0 hc hI hVM hVN (fun t => perim t) hArea hIso).
Qed.
End SubgraphPositiveSobolev.
