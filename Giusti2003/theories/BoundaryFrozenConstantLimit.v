(** Giusti (2003), Proposition 10.1 and (10.8).
    The frozen constant form remains coercive on a quadratic-mean
    limit of gradients of smooth compact tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric InnerProductUP HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EuclideanRankOneInner EllipticSystemForms EllipticTestExtension
  EllipticPartialEnergy EllipticL2 RealMetricBackground BorelFunctionUP BorelFunctionBasic
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureSubsetIntegral RestrictedIntegralIdentity MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality AdmissibleDeformationRectifiableRestriction
  MeasurableFunctionUP SummableRealFunctionUP PartialFunctionBasic MeasurableGraphEquivalence
  VectorDaniellPairingMeasurability VectorDaniellHypotheses RadialHolderExtensionPolar
  MeasureLpNorm ExtendedRealOrderTopology ExtendedRealOrderLimit RealErrorOrderLimit.
From Giusti2003 Require Import ConstantCoefficientCoercivity BoundaryEnergyPassage
  BoundaryFrozenWeakEnergy QuadraticMeanNormLimit BoundaryCoefficientMeasurability BoundarySupportedCoefficientPair.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFrozenConstantLimit.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation HN := (real_norm_metric_space GH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Variable U : set E.
Hypothesis hUM : measure_measurable Leb U.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation MH f := (is_measure_measurable_function mu (partial_function_total (f : E -> HT))).
Local Notation F f := (partial_function_total (f : E -> HN)).
Local Notation d S f := (@current_map_differential R m k S f).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation Lim z a := (extended_order_limit (fun j => (z j)%:E) a%:E).
Local Notation rank_one := (@euclidean_rank_one_hom R m k).
Variable A0 : S_m H R^o 2.
Variables c M : R.
Hypotheses (hc : 0 < c) (hM : 0 < M) (hBound : (op A0 <= M%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A0 (rank_one v w) (rank_one v w)).
Hypothesis hSep : is_separable_normed_space GH.
Local Notation P f g := (fun x => elliptic_form_value A0 (f x) (g x)).
Local Notation PE f g := (elliptic_partial_energy_integrand (fun _ => A0) (F f) (F g)).

Local Lemma giusti_10_1_square_order_limit (b : nat -> R) v :
  Lim b v -> Lim (fun j => (b j)^+2) (v^+2).
Proof.
move=> hb; apply: real_error_extended_order_limit=> epsilon he.
pose C := 2*`|v|+1.
have hC : 0 < C by apply: lt_le_trans (@ltr01 R) _; rewrite /C lerDr mulr_ge0 ?ler0n ?normr_ge0.
have [J hJ] := @extended_finite_order_limit_error R b v 1 hb ltr01.
have [K hK] := @extended_finite_order_limit_error R b v (epsilon/C) hb (divr_gt0 he hC).
exists (maxn J K)=> j hj.
have /andP[hJj hKj] : ((J <= j) && (K <= j))%N by rewrite -geq_max.
have e : (b j)^+2-v^+2 = (b j-v)*(b j+v) by ring.
have hT : `|b j+v| <= C.
  have eT : b j+v = (b j-v)+(2*v) by ring.
  rewrite eT.
  apply: le_trans (ler_normD _ _) _.
  rewrite /C normrM (ger0_norm (ler0n R 2)) addrC.
  exact: lerD (lexx _) (ltW (hJ j hJj)).
rewrite e normrM.
apply: le_lt_trans (@ler_wpM2l R (`|b j-v|) (normr_ge0 _) _ _ hT) _.
by move: (hK j hKj); rewrite ltr_pdivlMr.
Qed.

Theorem giusti_10_1_frozen_constant_limit (W : X -> H) (theta : nat -> X -> Y) w (errors : nat -> R) :
  MH W -> I (SqH W) w ->
  (forall j, is_elliptic_system_test U (theta j) /\ MH (d setT (theta j))) ->
  (forall j, MH (fun x => d setT (theta j) x-W x) /\ I (SqH (fun x => d setT (theta j) x-W x)) (errors j)) ->
  Lim errors 0 ->
  exists a : R, I (P W W) a /\ c*w <= a.
Proof.
move=> hW hw hTheta hErr hL.
pose Wj j := d setT (theta j).
have hB p q : is_borel_function (fun _ : E => (elliptic_form_value A0 p q : RT)).
  apply: continuous_borel_function.
  exact: cst_continuous.
have agree j (f : H -> R) a :
    I (fun x => f (d U (theta j) x)) a -> I (fun x => f (Wj j x)) a.
  move=> hi.
  have [hOn _] := @elliptic_test_restricted_gradient R m k U (theta j) (hTheta j).1.
  apply: (@measure_integral_almost_equal R E mu hm _ _ _ hi).
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
  exists ((f (Wj j x))%:E); rewrite !real_total_integrand_graph.
  by rewrite /Wj hOn.
have each j : exists q a : R, I (SqH (Wj j)) q /\ I (P (Wj j) (Wj j)) a /\ c*q <= a.
  have [q [a [hq [ha hA]]]] := @giusti_5_1_smooth_test_coercivity R m k U A0 c (theta j) hc hRank (hTheta j).1.
  have hq' := (@restricted_integral_zero_extension_iff R E Leb hLeb U _ _ hUM).2 hq.
  have ha' := (@restricted_integral_zero_extension_iff R E Leb hLeb U _ _ hUM).2 ha.
  exists q,a; split; first exact: (agree j (fun z => (NH z)^+2) q hq').
  split=> //.
  exact: (agree j (fun z => elliptic_form_value A0 z z) a ha').
have step j : exists qa : R*R, I (SqH (Wj j)) qa.1 /\ I (P (Wj j) (Wj j)) qa.2 /\ c*qa.1 <= qa.2.
  have [q [a h]] := each j.
  by exists (q,a).
have [qa hqa] := choice step.
pose q j := (qa j).1.
pose a j := (qa j).2.
have [p [hp _]] := @giusti_10_1_supported_coefficient_pair_integral R m k U (fun _ => A0) hB
  W W M w w (ltW hM) (fun _ _ => hBound) hW hW hw hw.
have nonneg f s : I (SqH f) s -> 0 <= s.
  move=> hI.
  have h := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (NH (f x))) hI.
  by rewrite lee_fin in h.
have h0 := nonneg W w hw.
have hq0 j := nonneg (Wj j) (q j) (hqa j).1.
have he0 j := nonneg (fun x => Wj j x-W x) (errors j) (hErr j).2.
have hRoot := @giusti_quadratic_mean_norm_limit R E H dotH hH hSep mu hm W Wj w q errors
  hW h0 hw (fun j => conj (hTheta j).2 (conj (hq0 j) (hqa j).1))
  (fun j => conj (hErr j).1 (conj (he0 j) (hErr j).2)) hL.
have hSquare := @giusti_10_1_square_order_limit _ _ hRoot.
have hErrRoot : Lim (fun j => Num.sqrt (errors j)) 0.
  apply: real_error_extended_order_limit=> epsilon hepsilon.
  have [N hN] := @extended_finite_order_limit_error R errors 0 (epsilon^+2) hL (exprn_gt0 _ hepsilon).
  exists N=> j hj.
  have h := hN j hj.
  rewrite subr0 (ger0_norm (he0 j)) in h.
  by rewrite subr0 (ger0_norm (sqrtr_ge0 _)) -(ltr_sqr (sqrtr_ge0 _) (ltW hepsilon)) sqr_sqrtr.
have hMeas f g : MH f -> MH g -> is_measure_measurable_function mu (PE f g).
  move=> hf hg.
  have h := @giusti_10_3_chart_total_pairing_measurable R m k (fun _ => A0) hB U f g hf hg.
  apply: (@measurable_function_graph_equivalent R E (extended_real_line R) mu _ _ _ h)=> x z.
  rewrite real_total_integrand_graph elliptic_partial_energy_integrand_graph; split.
  - by move=> hz; exists (f x),(g x).
  by move=> [y [y' [<- [<- ->]]]].
have hpC := @giusti_10_1_frozen_weak_cutoff_energy R E H dotH hH mu hm (fun _ => A0) M hM
  (fun _ => hBound) W Wj (Num.sqrt w) c p (fun j => Num.sqrt (q j)) a
  (fun j => Num.sqrt (errors j)) (elliptic_inner_norm_measurable hm hW)
  (giusti_quadratic_mean_norm hm h0 hW hw) hp.
have hStep j :
    is_measure_measurable_function mu (F (Wj j)) /\
    measure_lp_norm mu NH 2 (F (Wj j)) = (Num.sqrt (q j))%:E /\ I (P (Wj j) (Wj j)) (a j).
  exact: (conj (elliptic_inner_norm_measurable hm (hTheta j).2)
    (conj (giusti_quadratic_mean_norm hm (hq0 j) (hTheta j).2 (hqa j).1) (hqa j).2.1)).
have hDiff j :
    is_measure_measurable_function mu (F (fun x => Wj j x-W x)) /\
    measure_lp_norm mu NH 2 (F (fun x => Wj j x-W x)) = (Num.sqrt (errors j))%:E /\
    is_measure_measurable_function mu (PE (Wj j) (fun x => Wj j x-W x)) /\
    is_measure_measurable_function mu (PE W (fun x => Wj j x-W x)).
  exact: (conj (elliptic_inner_norm_measurable hm (hErr j).1)
    (conj (giusti_quadratic_mean_norm hm (he0 j) (hErr j).1 (hErr j).2)
    (conj (hMeas _ _ (hTheta j).2 (hErr j).1) (hMeas _ _ hW (hErr j).1)))).
have hC := hpC hStep hDiff hRoot hSquare hErrRoot.
have hLe j : c*(Num.sqrt (q j))^+2 <= a j.
  by rewrite sqr_sqrtr //; exact: (hqa j).2.2.
exists p; split=> //.
by move: (hC hLe); rewrite sqr_sqrtr.
Qed.
End BoundaryFrozenConstantLimit.
