(** Giusti (2003), section 10.3, the regular-boundary argument.
    Apply Theorems 10.11 and 10.13 to the actual strong volume
    equation in a flattened patch, with constants uniform in the
    solution and in the original volume datum. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanLebesgueDimensions FiniteCoordinates InnerProductUP InnerMetric InnerNorm InnerNormInequalities
  Hom RealNormUP HilbertFormCompactness VectorDaniellHypotheses FiniteNormMetricPolish HomCompositionDeterminant
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  PartialFunctionBasic MeasurableFunctionUP MeasurableTotalBasic SummableRealFunctionUP
  LatticeL1ApproximationLaws RadialHolderExtensionPolar
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms CurrentMapDifferential
  Bilinear RealMetricBackground BorelFunctionBasic BorelFunctionUP RealPower RealPowerExponentOrder.
From Giusti2003 Require Import BoundaryHalfCube BoundarySquareRestriction BoundaryActualTraceErrors
  BoundaryMatchingTraceSubtraction BoundaryGradientMorrey BoundaryGradientCampanato
  BoundaryCampanatoMeanMonotonicity DirichletGradientAssembly.
From Federer Require Import MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasurableAlmostModification.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryHessianMorrey BoundaryHessianCampanato
  BoundaryHessianCampanatoIteration BoundaryHessianCoefficientContraction.
From Giusti2003 Require Import BoundaryUniformChartVolumeRates.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryVolumeHessianEndpoint.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation MY W f a := (M W YT f /\ I W (fun x => (NY (f x))^+2) a).
Local Notation MH W f a := (M W HT f /\ I W (fun x => (NH (f x))^+2) a).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation e := (@coordinate_basis R m).
Local Notation Form := (S_m H R^o 2).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z)).
Local Notation RT := (real_line_metric R).
Local Notation a := (@elliptic_form_value R H).
Variables (A : X -> Form) (A0 : Form).
Variables (outer L c M0 eta : R) (omega : R -> R).
Hypotheses (hOuter : 0 < outer) (hOuter1 : outer <= 1) (hL : 0 <= L)
  (hB : forall p q, is_borel_function (fun x : E => (a (A x) p q : RT)))
  (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= a A0 (rank v w) (rank v w))
  (hM0 : 0 < M0) (hEta : 0 < eta) (hEta1 : eta < 1)
  (hA0 : (op A0 <= M0%:E)%E).
Hypotheses (hOmega : forall s, 0 < s -> s < outer -> 0 <= omega s <= L*real_power s 1)
  (hFreeze : forall s, 0 < s -> s < outer -> forall x, Q s x -> (op (A0-A x)%R <= (omega s)%:E)%E)
  (hMod : forall eps, 0 < eps -> exists r, 0 < r /\
    forall s, 0 < s -> s < r -> (omega s)^+2 <= eps).
Variables (P : X -> Hom H Y) (C0 L0 : R).
Hypotheses (hC0 : 0 <= C0) (hL0 : 0 <= L0)
  (hP0 : forall w, NY (P 0 w) <= C0*NH w)
  (hP : forall s, 0 < s -> s < outer -> forall x, Q s x -> forall w : H,
    NY (P x w-P 0 w) <= (L0*s)*NH w).
Local Notation v g F x := (g x+P x (F x)).
Local Notation pow s := (real_power s m%:R).

Hypothesis hBound : forall x, Q outer x -> (op (A x) <= M0%:E)%E.
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation contract := (@giusti_10_44_hessian_contraction R m k).
Local Notation sq G := (fun x => \sum_(i < m) (NH (G i x))^+2).
Local Notation cen G avg := (fun i x => G i x-build (avg i)).
Local Notation qi s := (@giusti_10_7_half_cube_interior R n s).
Local Notation wd F G := (forall i l j, has_weak_derivative (qi outer)
  (gt_one_coordinate_multiindex i) (fun x => F x (e l) j) (fun x => G i x (e l) j)).

Theorem giusti_10_13_chart_volume_hessian_endpoints :
  exists beta r0 K0 K1, 0 < beta /\ beta < m%:R /\ m%:R <= beta+2 /\
    0 < r0 /\ r0 < outer /\ 0 <= K0 /\ 0 <= K1 /\
    forall (u g : X -> Y) (F : X -> H) (G : 'I_m -> X -> H) b0 (b : 'I_m -> R) A1,
      @giusti_10_32_flat_trace R n k u F -> MH (Q outer) F b0 -> 0 <= A1 ->
      (forall s, 0 < s -> s < outer -> forall phi, is_elliptic_system_test (Q s) phi -> exists d : R,
        I half (fun x => a (A x) (F x) (D phi x)) d /\ I half (fun x => dotY (g x) (phi x)) d) ->
      (forall s, 0 < s -> s < outer -> exists q, MY (Q s) g q /\ q <= A1*pow s) ->
      wd F G -> (forall i, MH (Q outer) (G i) (b i)) ->
      measure_almost_everywhere (mu (Q outer)) [set x : E | v g F x = -contract (A x) (fun i => G i x)] ->
      forall s, 0 < s -> s < r0 ->
      let B := b0+A1+(\sum_i b i) in
      (exists a0, I (Q s) (sq G) a0 /\ 0 <= a0 <= K0*B*real_power s beta) /\
      (exists avg a1, I (Q s) (sq (cen G avg)) a1 /\ 0 <= a1 <= K1*B*pow s).
Proof.
have hm0 : 0 < (m%:R : R) by rewrite ltr0n.
have hExp : (m%:R : R) < m%:R+2*1 by rewrite mulr1 ltrDl ltr0n.
have [beta [hb [hbM hbM2]]] := @giusti_10_13_morrey_exponent R m%:R 1 m%:R hm0 hExp.
rewrite mulr1 in hbM2.
have hOm0 s hs hS := (andP (@hOmega s hs hS)).1.
have [t0 [E0 [ht0 [hT0 [hE0 hMorrey]]]]] :=
  @giusti_10_11_half_cube_hessian_morrey R n k A A0 omega outer beta c M0 eta
    hb hbM hOuter hB hc hRank hM0 hA0 hEta hEta1 hOm0 hFreeze hMod.
have [delta [t1 [E1 [hd [hdM [hdM2 [ht1 [hT1 [hE1 hCamp]]]]]]]]] :=
  @giusti_10_13_half_cube_hessian_campanato R n k A A0 omega outer 1 m%:R L c M0 eta
    hOuter (lexx _) hm0 hExp hL hB hc hRank hM0 hA0 hEta hEta1 hOmega hFreeze hMod.
rewrite mulr1 in hdM2.
have [U0 [V0 [hU0 [hV0 hR0]]]] :=
  @giusti_10_13_uniform_chart_volume_rates R n k A A0 outer L c M0 eta omega
    hOuter hOuter1 hL hB hc hRank hM0 hEta hEta1 hA0 hOmega hFreeze hMod
    P C0 L0 hC0 hL0 hP0 hP beta hb hbM (ltW hbM2).
have [U1 [V1 [hU1 [hV1 hR1]]]] :=
  @giusti_10_13_uniform_chart_volume_rates R n k A A0 outer L c M0 eta omega
    hOuter hOuter1 hL hB hc hRank hM0 hEta hEta1 hA0 hOmega hFreeze hMod
    P C0 L0 hC0 hL0 hP0 hP delta hd hdM (ltW hdM2).
pose r0 := Order.min t0 t1.
pose K0 := E0*(1+U0).
pose K1 := E1*(1+U1+V1).
have ht : 0 < r0 by rewrite /r0 lt_min ht0 ht1.
have htT0 : r0 <= t0 by rewrite /r0 ge_min lexx.
have htT1 : r0 <= t1 by rewrite /r0 ge_min lexx orbT.
exists beta,r0,K0,K1; split=> //; split=> //; split; first exact (ltW hbM2).
split=> //; split; first exact: le_lt_trans htT0 hT0.
split; first exact: mulr_ge0 hE0 (addr_ge0 ler01 hU0).
split; first exact: mulr_ge0 hE1 (addr_ge0 (addr_ge0 ler01 hU1) hV1).
move=> u g F G b0 b A1 hTrace hF hA1 hW hg hDG hG hAE s hs hS.
pose load x := v g F x.
pose d x := contract (A x) (fun i => G i x).
have [hd0 _] := @giusti_10_44_hessian_contraction_square R m k (Q outer) A G hB M0 b
  (ltW hM0) hBound hG.
have hSep := @finite_norm_metric_separable R Y NY (inner_norm_real_norm hY) k
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hN := @giusti_10_5_actual_field_difference_measurable R E Y _ hY (mu (Q outer)) (hm (Q outer))
  hSep (fun _ => 0) d (@measurable_total_constant R E YT (mu (Q outer)) (hm (Q outer)) 0) hd0.
have eD : (fun x => (0:Y)-d x) = fun x => -d x by apply: funext=> x; rewrite sub0r.
rewrite eD in hN.
have hM : M (Q outer) YT load.
  apply: (@measurable_function_almost_equal R E YT (mu (Q outer)) (hm (Q outer)) _ _ hN).
  apply: (@measure_almost_everywhere_mono R E (mu (Q outer)) (hm (Q outer)) _ _ _ hAE)=> x hx.
  by exists (load x); split; first exact: esym hx.
have [hData0 _] := @hR0 u g F b0 A1 hTrace hF hA1 hW hg hM.
have [hData1 hData1c] := @hR1 u g F b0 A1 hTrace hF hA1 hW hg hM.
have hb0 := @total_integral_nonnegative R E (mu (Q outer)) _ _ (hm (Q outer))
  (fun x => sqr_ge0 (NH (F x))) hF.2.
rewrite lee_fin in hb0.
have hb1 i : 0 <= b i.
  have hi := @total_integral_nonnegative R E (mu (Q outer)) _ _ (hm (Q outer))
    (fun x => sqr_ge0 (NH (G i x))) (hG i).2.
  by rewrite lee_fin in hi.
have hSum : 0 <= \sum_i b i by apply: sumr_ge0=> i _; exact: hb1 i.
have hBudget0 := mulr_ge0 hU0 (addr_ge0 hb0 hA1).
have hBudget1 := mulr_ge0 hU1 (addr_ge0 hb0 hA1).
have hBudget1c := mulr_ge0 hV1 (addr_ge0 hb0 hA1).
pose B := b0+A1+(\sum_i b i).
have hB1 : b0+A1 <= B by rewrite /B lerDl.
have hB2 : (\sum_i b i) <= B by rewrite /B lerDr addr_ge0.
have hCap0 : E0*((\sum_i b i)+U0*(b0+A1)) <= K0*B.
  have e0 : K0*B = E0*(B+U0*B) by rewrite /K0; ring.
  rewrite e0; apply: (@ler_wpM2l R _ hE0).
  exact: lerD hB2 (@ler_wpM2l R _ hU0 _ _ hB1).
have hCap1 : E1*((\sum_i b i)+U1*(b0+A1)+V1*(b0+A1)) <= K1*B.
  have e0 : K1*B = E1*(B+U1*B+V1*B) by rewrite /K1; ring.
  rewrite e0; apply: (@ler_wpM2l R _ hE1).
  exact: lerD (lerD hB2 (@ler_wpM2l R _ hU1 _ _ hB1)) (@ler_wpM2l R _ hV1 _ _ hB1).
split.
- have [a0 [ha0 /andP[ha00 ha0B]]] := @hMorrey u load F G b (U0*(b0+A1))
    hTrace hDG hAE hG hBudget0 hData0 s hs (lt_le_trans hS htT0).
  exists a0; split; first exact ha0.
  have h := le_trans ha0B (@ler_wpM2r R (real_power s beta) (real_power_nonnegative _ _) _ _ hCap0).
  by rewrite ha00 h.
have [avg [a1 [_ [ha1 /andP[ha10 ha1B]]]]] := @hCamp u load F G b (U1*(b0+A1)) (V1*(b0+A1))
  hTrace hDG hAE hG hBudget1 hBudget1c hData1 hData1c s hs (lt_le_trans hS htT1).
exists avg,a1; split; first exact ha1.
have h := le_trans ha1B (@ler_wpM2r R (pow s) (real_power_nonnegative _ _) _ _ hCap1).
by rewrite ha10 h.
Qed.
End BoundaryVolumeHessianEndpoint.
