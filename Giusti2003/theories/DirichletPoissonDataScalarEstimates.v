(** Giusti (2003), section 10.4, and Gilbarg and Trudinger (2001),
    Theorem 7.26(ii). Bound the lower derivative norms of the
    Dirichlet solution by the quadratic data and the higher-exponent
    Hessian bounds on the unit ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  EuclideanCoordinateMetric FiniteCoordinates FieldCoordinateFunctional Hom NormDifferentialUP
  CoveringFamilyUP MetricClosedBalls EllipticInwardBalls MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP
  ExtendedRealOrderLimit EllipticSystemForms CurrentMapDifferential ClassOneWeakHarmonic MeasureIntegralUniqueness.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import DirichletGradientAssembly BoundaryTangentialGradientMoment BoundaryScalarProjectionMoment.
From Federer Require Import EuclideanBallVolume EllipticFiniteTestIntegrals FiniteNormMetricPolish
  RestrictedFunctionMeasurability FiniteBorelProductRestriction MeasurableTotalBasic
  RadialHolderExtensionPolar MeasureAlmostUP MeasureAlmostBasic Bilinear BilinearNegation.
From Giusti2003 Require Import BoundaryHessianColumnAssembly BoundaryHessianCentredComparison
  BoundaryActualTraceErrors BoundaryBoundedVolumeMoments.
From Federer Require Import MeasurableNormPower MeasurableGraphEquivalence PartialNormPower ExtendedRealOrderTopology VectorDaniellPairingMeasurability MeasureIntegralComparison PartialExtendedOrderLoci
  MeasureNonnegativeFiniteIntegral MeasureIntegralGraphEquivalence PartialFunctionUP MeasureIntegralUniqueness
  RealPower RealPowerNaturalHausdorff EllipticIntegrationByParts GradientKernelConvolution.
From GT2001 Require Import PotentialLpHolder SobolevGradientLength.
From Federer Require Import TotalScalarLpFiniteSeminorm TotalScalarLpClosure TotalScalarLpNormLaws
  ConjugateExponents HilbertFormCompactness RealNormUP NormMetric HomCompositionDeterminant
  FunctionLatticeSeminormUP SobolevSquareIntegral.
From GT2001 Require Import PotentialMorreyMollification.
From GT2001 Require Import PotentialMorreyWeakMixedBall.
From Giusti2003 Require Import DirichletBallPoissonData.
From Giusti2003 Require Import DirichletScalarZeroExtension.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletPoissonDataScalarEstimates.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation e := (@coordinate_basis R m).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ball := [set x : E | `|x| < 1].
Local Notation nu := (measure_restrict Leb ball).
Local Notation hn := (measure_restrict_is_measure hLeb ball).
Local Notation I f a := (is_measure_integral nu (real_total_integrand f) a%:E).
Local Notation M V f := (is_measure_measurable_function nu (partial_function_total (f : E -> V))).
Local Notation LY := (total_scalar_lp nu (2:R)%:E).
Local Notation D f := (@current_map_differential R m k ball f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation SY f := (fun x => (NY (f x))^+2).
Local Notation SH f := (fun x => (NH (f x))^+2).
Local Notation Hessian := ('I_m -> 'I_m -> 'I_k -> X -> R).
Local Notation total W := (fun x => \sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).

Variable hB : forall x, ball x -> norm_domain_interior NX ball x.
Variables K H0 : R.

Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation col W := (fun i x => build (fun l j => W l i j x)).
Local Notation ob := (@metric_open_ball R E).
Local Notation cap x s := (ob (0:E) 1 `&` ob x s).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation Icap W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation D0 g := (@giusti_10_63_poisson_data R n k hB K H0 g).
Local Notation V0 := (@euclidean_unit_ball_volume R m).

Local Notation Lp p := (total_scalar_lp nu p%:E).
Local Notation Mscalar f := (is_measure_measurable_function nu (total_scalar_function f)).
Local Notation power f p := (fun x => real_power `|f x| p).

Local Notation norm p := (finite_total_scalar_lp_norm nu p%:E).

Local Lemma giusti_10_63_scalar_power_bound (f Q : E -> R) p b :
  1 <= p -> Mscalar f -> I Q b -> (forall x, real_power `|f x| p <= Q x) ->
  Lp p f /\ norm p f <= real_power b p^-1.
Proof.
move=> hp hf hQ hLe.
have hp0 : 0 < p := lt_le_trans ltr01 hp.
have hM := @measurable_norm_positive_power R E R^o (fun z => `|z|) (@scalar_absolute_value_norm R)
  nu hn p (total_scalar_function f) hp0 hf.
have hMD : is_measure_measurable_function nu (real_total_integrand (power f p)).
  apply: (@measurable_function_graph_equivalent R E (extended_real_line R) nu _ _ _ hM)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  split.
  - by move=> [y [hy hz]]; change (f x=y) in hy; rewrite -hy in hz.
  by move=> hz; exists (f x).
have [a [ha hA]] := @real_total_dominated_integral R E nu hn _ _ b hMD hQ
  (fun x => ltac:(rewrite (ger0_norm (real_power_nonnegative _ _)); exact: hLe x)).
have ha0 : 0 <= a.
  have h := @total_integral_nonnegative R E nu _ _ hn (fun x => real_power_nonnegative _ _) ha.
  by rewrite lee_fin in h.
have [hLp hN] := @gt_scalar_lp_of_power R E nu hn p f a hp ha0 hf ha.
split=> //; rewrite hN.
have haB : a <= b by move: hA; rewrite ger0_norm.
exact: (@real_power_monotone R a b p^-1 ha0 haB ltac:(by rewrite invr_gt0)).
Qed.

Theorem giusti_10_63_scalar_ball_lp_bound p :
  2 <= p -> m%:R < p -> exists A B, 0 <= A /\ 0 <= B /\
    forall (f : X -> R) (w : 'I_m -> X -> R), LY f ->
    (forall j, Lp p (w j) /\ @has_weak_derivative R m ball hB 1%N
      (gt_one_coordinate_multiindex j) f (w j)) ->
    Lp p f /\ norm p f <= A*norm 2 f+B*(\sum_j norm p (w j)).
Proof.
move=> hp hMp.
pose U := [set x : E | NX (x-0)<1].
have eU : U=ball.
  by apply/seteqP; split=> x; rewrite /U /= subr0 inner_norm_topologyE.
pose hUI := @gt_ball_norm_domain_interior R m (0:E) 1.
pose q := finite_conjugate_exponent p.
pose q2 := finite_conjugate_exponent (2:R).
pose mm s := V0*s^+m.
pose Iota := m%:R+(1-m%:R)*q.
pose C := ((2:R)^+m/(m%:R*V0)).
pose F := real_power (m%:R*V0*Iota^-1) q^-1.
pose E0 := real_power (mm 1) p^-1.
pose A := (real_power (mm 1) q2^-1/mm (1/2))*E0.
pose B := (2*C*F*real_power 1 (1-m%:R/p))*E0.
have hV0 := (euclidean_unit_ball_volumeE R m).2.
have hd : 0 <= mm (1/2) by rewrite /mm mulr_ge0 ?exprn_ge0 ?divr_ge0 ?ler0n ?ler01 ?ltW.
have hA : 0 <= A.
  by rewrite /A mulr_ge0 ?divr_ge0 ?real_power_nonnegative.
have hC : 0 <= C by rewrite /C divr_ge0 ?exprn_ge0 ?ler0n //; exact: mulr_ge0 (ler0n _ _) (ltW hV0).
have hB0 : 0 <= B.
  exact: (mulr_ge0 (mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 2) hC)
    (real_power_nonnegative _ _)) (real_power_nonnegative _ _)) (real_power_nonnegative _ _)).
exists A,B; split=> //; split=> // f w hf hw.
have hTransfer j : @has_weak_derivative R m U hUI 1%N (gt_one_coordinate_multiindex j) f (w j).
  have hChange (P Q : set E) (hP : forall x, P x -> norm_domain_interior NX P x)
      (hQ : forall x, Q x -> norm_domain_interior NX Q x) :
    P=Q -> @has_weak_derivative R m P hP 1%N (gt_one_coordinate_multiindex j) f (w j) ->
    @has_weak_derivative R m Q hQ 1%N (gt_one_coordinate_multiindex j) f (w j).
    move=> e0; subst Q.
    by have -> : hQ=hP by apply: Prop_irrelevance.
  exact: (@hChange ball U hB hUI (esym eU) (hw j).2).
have hF : total_scalar_lp (mu U) (2:R)%:E f by rewrite eU.
have hW j : total_scalar_lp (mu U) p%:E (w j) by rewrite eU; exact: (hw j).1.
have [hLp hN] := @gt_7_26_weak_ball_mixed_lp_value_bound R m (0:E) p 1 2 f w
  ltac:(by rewrite ltn0Sn) hMp ltac:(by rewrite ltr1n) hp ltr01 hF (fun j => conj (hW j) (hTransfer j)).
pose W x := ([ffun j => w j x] : X).
change (total_scalar_lp (mu U) p%:E f) in hLp.
change (is_true (finite_total_scalar_lp_norm (mu U) p%:E f <=
  (real_power (mm 1) q2^-1/mm (1/2)*finite_total_scalar_lp_norm (mu U) (2:R)%:E f +
   2*C*F*real_power 1 (1-m%:R/p)*finite_total_scalar_lp_norm (mu U) p%:E (fun x => NX (W x)))*E0)) in hN.
rewrite eU in hLp hN.
split=> //.
have e1 j : (fun x => W x j)=w j by apply: funext=> x; rewrite /W ffunE.
have e2 j : (fun x => (0:X) j)=(fun _ : E => (0:R)) by apply: funext=> x; rewrite ffunE.
have hpE : (1 <= p%:E)%E by rewrite lee_fin; exact: le_trans (ler1n R 2) hp.
have hZ := @total_scalar_lp_zero R E nu hn p%:E hpE.
have hLen := @gt_sobolev_gradient_length_difference R E m nu hn p
  (le_trans (ler1n R 2) hp) W (fun _ => 0)
  (fun j => ltac:(by rewrite e1; exact: (hw j).1))
  (fun j => ltac:(by rewrite e2)).
have eLen : (fun x => NX (W x)-NX (0:X))=(fun x => NX (W x)) by apply: funext=> x; rewrite inner_norm0 subr0.
have eEntry j : (fun x => W x j-(0:X) j)=w j by apply: funext=> x; rewrite /W !ffunE subr0.
have eSum : (\sum_j norm p (fun x => W x j-(0:X) j)) = \sum_j norm p (w j).
  by apply: eq_bigr=> j _; rewrite eEntry.
rewrite eLen eSum in hLen.
apply: le_trans hN _.
rewrite mulrDl [(_*norm 2 f)*E0]mulrAC [(_*norm p _)*E0]mulrAC -/A -/B.
exact: lerD (lexx _) (@ler_wpM2l R B hB0 _ _ hLen).
Qed.
Theorem giusti_10_63_poisson_data_scalar_estimates p :
  2 <= p -> m%:R < p -> 0 <= H0 ->
  exists C1 C0, 0 <= C1 /\ 0 <= C0 /\ forall (g : X -> Y) (P : D0 g) B E0,
    0 <= B -> 0 <= E0 -> Num.sqrt (poisson_load_moment P) <= E0 ->
    (forall i, exists b, I (fun x => real_power (NH (col (poisson_hessian P) i x)) p) b /\
      b <= real_power B p) ->
    (forall i l j, Lp p (poisson_hessian P i l j) /\ norm p (poisson_hessian P i l j) <= B) /\
    (forall i j, Lp p (fun x => poisson_gradient P x (e i) j) /\
      norm p (fun x => poisson_gradient P x (e i) j) <= C1*(E0+B)) /\
    (forall j, Lp p (fun x => poisson_value P x j) /\
      norm p (fun x => poisson_value P x j) <= C0*(E0+B)).
Proof.
move=> hp hMp hH0.
have [A [G [hA [hG hUpgrade]]]] := giusti_10_63_scalar_ball_lp_bound hp hMp.
pose C1 := A*Num.sqrt H0+G * m%:R.
pose C0 := A*Num.sqrt H0+G * m%:R*C1.
have hC1 : 0 <= C1 by rewrite /C1 addr_ge0 ?mulr_ge0 ?sqrtr_ge0 ?ler0n.
have hC0 : 0 <= C0 by rewrite /C0 addr_ge0 ?mulr_ge0 ?sqrtr_ge0 ?ler0n.
exists C1,C0; split=> //; split=> // g P B E0 hB0 hE0 hE hMom.
have hp1 : 1 <= p := le_trans (ler1n R 2) hp.
have hp0 : 0 < p := lt_le_trans ltr01 hp1.
have hHess i l j : Lp p (poisson_hessian P i l j) /\ norm p (poisson_hessian P i l j) <= B.
  have [b [hb hQ]] := hMom l.
  have hLe x : real_power `|poisson_hessian P i l j x| p <= real_power (NH (col (poisson_hessian P) l x)) p.
    apply: (@real_power_monotone R _ _ p (normr_ge0 _) _ hp0).
    have h := @hom_entry_le_norm R m k (col (poisson_hessian P) l x) i j.
    by rewrite giusti_10_61_assembled_gradientE in h.
  have [hLp hN] := @giusti_10_63_scalar_power_bound (poisson_hessian P i l j) _ p b
    hp1 (poisson_second_derivative P i l j).1.2.1 hb hLe.
  split=> //.
  have hb0 : 0 <= b.
    have h := @total_integral_nonnegative R E nu _ _ hn (fun x => real_power_nonnegative _ _) hb.
    by rewrite lee_fin in h.
  have hBp := @real_power_monotone R b (real_power B p) p^-1 hb0 hQ ltac:(by rewrite invr_gt0).
  apply: le_trans hN _.
  by move: hBp; rewrite real_power_root_cancel.
have hMom0 (v : E -> R) b : (forall x, 0 <= v x) -> I v b -> 0 <= b.
  move=> hV hv.
  have h := @total_integral_nonnegative R E nu _ _ hn hV hv.
  by rewrite lee_fin in h.
have hV0 := @hMom0 _ _ (fun x => sqr_ge0 _) (poisson_value_quadratic P).2.
have hG0 := @hMom0 _ _ (fun x => sqr_ge0 _) (poisson_gradient_quadratic P).2.
have hL0 := @hMom0 _ _ (fun x => sqr_ge0 _) (poisson_load_quadratic P).
have hQuad d : 0 <= d -> d <= H0*poisson_load_moment P -> Num.sqrt d <= Num.sqrt H0*E0.
  move=> hd hdB.
  have hMid : Num.sqrt d <= Num.sqrt (H0*poisson_load_moment P) by rewrite ler_sqrt // mulr_ge0.
  apply: le_trans hMid _.
  rewrite sqrtrM //.
  exact: (@ler_wpM2l R _ (sqrtr_ge0 _) _ _ hE).
have hVQ : Num.sqrt (poisson_value_moment P) <= Num.sqrt H0*E0.
  apply: hQuad hV0 _.
  apply: le_trans _ (poisson_energy_bound P).
  by rewrite -addrA lerDl addr_ge0.
have hGQ : Num.sqrt (poisson_gradient_moment P) <= Num.sqrt H0*E0.
  apply: hQuad hG0 _.
  apply: le_trans _ (poisson_energy_bound P).
  by rewrite [poisson_value_moment P+_]addrC -addrA lerDl addr_ge0.
have hV2 j : LY (fun x => poisson_value P x j) /\ norm 2 (fun x => poisson_value P x j) <= Num.sqrt H0*E0.
  pose proj := @field_coordinate_functional R k j.
  have [hL /andP[_ hN]] := @giusti_10_63_projected_ltwo_norm_bound R m ball Y dotY hY
    proj (@euclidean_coordinate_norm_bound R k j) _ _ (poisson_value_quadratic P).1 (poisson_value_quadratic P).2.
  exact: (conj hL (le_trans hN hVQ)).
have hG2 i j : LY (fun x => poisson_gradient P x (e i) j) /\
    norm 2 (fun x => poisson_gradient P x (e i) j) <= Num.sqrt H0*E0.
  pose proj := hom_comp (@field_coordinate_functional R k j) (@hom_evaluation R m k (e i)).
  have hP0 v : `|proj v| <= NH v by rewrite /proj hom_compE hom_evaluationE; exact: hom_entry_le_norm.
  have [hL /andP[_ hN]] := @giusti_10_63_projected_ltwo_norm_bound R m ball H dotH hH
    proj hP0 _ _ (poisson_gradient_quadratic P).1 (poisson_gradient_quadratic P).2.
  have e0 : (fun x => proj (poisson_gradient P x)) = (fun x => poisson_gradient P x (e i) j).
    by apply: funext=> x; rewrite /proj hom_compE hom_evaluationE.
  rewrite e0 in hL hN.
  exact: (conj hL (le_trans hN hGQ)).
have hGrad i j : Lp p (fun x => poisson_gradient P x (e i) j) /\
    norm p (fun x => poisson_gradient P x (e i) j) <= C1*(E0+B).
  have [hLp hN] := @hUpgrade _ (fun l => poisson_hessian P l i j) (hG2 i j).1
    (fun l => conj (hHess l i j).1 (poisson_second_derivative P l i j).2).
  split=> //; apply: le_trans hN _.
  have hSum : (\sum_l norm p (poisson_hessian P l i j)) <= m%:R*B.
    have h0 : (\sum_l norm p (poisson_hessian P l i j)) <= \sum_(l < m) B.
      by apply: ler_sum=> l _; exact: (hHess l i j).2.
    by move: h0; rewrite sumr_const card_ord mulr_natl.
  have hBase := lerD (@ler_wpM2l R A hA _ _ (hG2 i j).2) (@ler_wpM2l R G hG _ _ hSum).
  apply: le_trans hBase _.
  have e0 : C1*(E0+B) = (A*(Num.sqrt H0*E0)+G*(m%:R*B)) +
      (A*Num.sqrt H0*B+G * m%:R*E0) by rewrite /C1; ring.
  by rewrite e0 lerDl addr_ge0 ?mulr_ge0 ?sqrtr_ge0 ?ler0n.
split=> //; split=> // j.
have [hLp hN] := @hUpgrade _ (fun i x => poisson_gradient P x (e i) j) (hV2 j).1
  (fun i => conj (hGrad i j).1 (poisson_first_derivative P i j)).
split=> //; apply: le_trans hN _.
have hSum : (\sum_i norm p (fun x => poisson_gradient P x (e i) j)) <= m%:R*(C1*(E0+B)).
  have h0 : (\sum_i norm p (fun x => poisson_gradient P x (e i) j)) <= \sum_(i < m) (C1*(E0+B)).
    by apply: ler_sum=> i _; exact: (hGrad i j).2.
  by move: h0; rewrite sumr_const card_ord mulr_natl.
have hBase := lerD (@ler_wpM2l R A hA _ _ (hV2 j).2) (@ler_wpM2l R G hG _ _ hSum).
apply: le_trans hBase _.
have e0 : C0*(E0+B) = (A*(Num.sqrt H0*E0)+G*(m%:R*(C1*(E0+B)))) +
    A*Num.sqrt H0*B by rewrite /C0; ring.
by rewrite e0 lerDl ?mulr_ge0 ?sqrtr_ge0.
Qed.
End DirichletPoissonDataScalarEstimates.
