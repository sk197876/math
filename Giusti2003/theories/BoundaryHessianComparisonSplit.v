(** Giusti (2003), section 10.2, proof of (10.38) and (10.39).
    Subtract the zero-trace volume comparison on the outer half-cube.
    On the concentric half-cube retain both the homogeneous trace
    equation and the actual weak Hessian splitting. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerProductUP
  HilbertFormCompactness RealNormUP NormDifferentialUP Hom CurrentMapDifferential
  EllipticSystemForms EllipticSymbolOperator SymmetricForms MeasureUP
  MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence AdmissibleDeformationRectifiableRestriction SummableRealFunctionUP
  PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP TotalScalarLpClosure
  RealPower EuclideanBallVolume TopologicalBorel TotalScalarCutoff Bilinear
  EuclideanRankOneInner EuclideanStiefelInnerSplitting InnerProductRestriction
  SymmetricOperatorNorm RealMetricBackground BorelFunctionUP BorelFunctionBasic NormRegularityOperations
  HomCompositionDeterminant FiniteNormMetricPolish RadialHolderExtensionPolar LatticeL1ApproximationLaws
  EllipticTestExtension EllipticFiniteTestIntegrals ClassOneWeakHarmonic MeasureAlmostUP MeasureAlmostBasic
  ExtendedRealOrderLimit EuclideanCoordinateMetric FieldCoordinateFunctional
  EllipticLegendreSufficiency MeasureIntegralUniqueness.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundaryZeroExtendedField BoundaryScalarProjectionMoment BoundaryChartZeroTraceTest.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative.
From Giusti2003 Require Import BoundaryLocalisedVolumeHessian BoundaryNormalSecondEstimate BoundaryHessianFullMoment.
From Giusti2003 Require Import BoundaryTangentialDerivativeIteration BoundarySquareRestriction
  DirichletGradientAssembly BoundaryWeakDerivativeRestriction.
From Giusti2003 Require Import BoundaryHalfCubeVolumeHessian BoundaryDirichletZeroExtension
  BoundaryMatchingTraceSubtraction BoundaryWeakComparisonSubtraction BoundaryHessianFieldMoments.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianComparisonSplit.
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
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation Qi s := (@giusti_10_7_half_cube_interior R n s).
Local Notation cube s := (@giusti_10_20_full_cube R n s).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation MY W f a := (M W YT f /\ I W (fun x => (NY (f x))^+2) a).
Local Notation MH W f a := (M W HT f /\ I W (fun x => (NH (f x))^+2) a).
Local Notation cut W := (@giusti_10_1_zero_field R E _ W).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Variables (A : S_m H R^o 2) (c : R).
Hypotheses (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).
Local Notation a := (elliptic_form_value A).


Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation RT := (real_line_metric R).
Local Notation op := (symmetric_operator_norm GH.1 NS).
Local Notation e := (@coordinate_basis R m).
Local Notation W0 r := (r/2).
Local Notation Wsq W x := (\sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).
Variable M0 : R.
Hypotheses (hM0 : 0 < M0) (hA : (op A <= M0%:E)%E).


Variable eta : R.
Local Notation TD s u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => cube (eta^+j*s)) 0%N u F).
Local Notation Trace u F := (@giusti_10_32_flat_trace R n k u F).
Local Notation col Z i x := (@giusti_10_61_assemble_gradient R m k (fun l j => Z i l j x)).
Local Notation Full G x := (\sum_(i < m) (NH (G i x))^+2).
Local Notation weak r i := (has_weak_derivative (Qi r) (gt_one_coordinate_multiindex i)).
Local Notation entry F l j := (fun x => F x (e l) j).

Theorem giusti_10_38_half_cube_hessian_comparison_split :
  exists C : R, 0 <= C /\ forall r : R, 0 < r ->
  forall (u g : X -> Y) (F : X -> H) (G : 'I_m -> X -> H) g0,
    Trace u F -> MY (Q r) g g0 ->
    (forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
      I half (fun x => a (F x) (D phi x)) s /\ I half (fun x => dotY (g x) (phi x)) s) ->
    (forall i l j, weak r i (entry F l j) (entry (G i) l j)) ->
  exists (v z : X -> Y) (Fv Fz : X -> H) (Gv Gz : 'I_m -> X -> H) b d,
    (forall x, u x=v x+z x) /\ (forall x, F x=Fv x+Fz x) /\
    (forall i x, G i x=Gv i x+Gz i x) /\
    TD (W0 r) v Fv /\ I (Q (W0 r)) (fun x => (NH (Fv x))^+2) b /\
    (forall i l j, weak (W0 r) i (entry Fv l j) (entry (Gv i) l j)) /\
    (forall i, exists di, MH (Q (W0 r)) (Gz i) di) /\
    I (Q (W0 r)) (fun x => Full Gz x) d /\ d <= C*g0.
Proof.
have [C [hC hComp]] := @giusti_10_35_half_cube_volume_hessian R n k A c hc hRank M0 hM0 hA.
exists C; split=> // r hr u g F G g0 hTrace hg hWeak hD2.
have hz := @hComp r hr g g0 hg.
destruct hz as (z & Fz & theta & p & q & a_j & b_j & W & d & hZ & hFz & hEq & hT & hAj & hBj & hLA &
  hLB & hW & hD & hCap).
pose v x := u x-z x.
pose Fv x := F x-Fz x.
pose Gz i x := col W i x.
pose Gv i x := G i x-Gz i x.
have hr0 : 0 < W0 r by rewrite divr_gt0 ?ltr0n.
have hr01 : W0 r <= r by rewrite ler_pdivrMr ?ltr0n // -{1}(mulr1 r) ler_pM2l ?ler1n.
have hSub := @giusti_10_7_half_cube_nested R n (W0 r) r hr01.
have eQ : half `&` cube (eta^+0*(W0 r))=Q (W0 r).
  by rewrite expr0 mul1r (@giusti_10_20_full_cube_half R n (W0 r) hr0).
have hEq0 phi : is_elliptic_system_test (half `&` cube (eta^+0*(W0 r))) phi ->
    exists s : R, I half (fun x => a (F x) (D phi x)) s /\ I half (fun x => a (Fz x) (D phi x)) s.
  rewrite eQ=> hPhi.
  have hPhi0 := @giusti_10_32_test_in_larger_domain R m k (Q (W0 r)) (Q r) hSub (Qi r) phi hPhi.
  have [s [hs hS]] := hWeak phi hPhi0.
  have [s0 [hs0 hS0]] := hEq phi hPhi0.
  have hE : I half (fun x => dotY (cut (Q r) g x) (phi x)) s.
    have [K [_ [hK hOff]]] := hPhi0.2.
    apply: (measure_integral_graph_equivalent _ hS)=> x w.
    rewrite !real_total_integrand_graph.
    case: (pselect (Q r x))=> hx; first by rewrite giusti_10_1_zero_field_on.
    have h0 := hOff x (fun h => hx (@hK x h)).
    by rewrite h0 !(bil0r (inner_bilinear hY)).
  have es := EFin_inj (measure_integral_unique hS0 hE).
  exists s; split; first exact: hs.
  by rewrite -es.
have hTz : Trace z Fz.
  exists theta,p,q,a_j,b_j; exact: (conj hZ (conj hFz (conj hT (conj hAj (conj hBj (conj hLA hLB)))))).
have hTD := @giusti_10_32_matching_trace_subtraction R n k A (fun j => cube (eta^+j*(W0 r))) 0%N
  u z F Fz hEq0 hTrace hTz.
have hUM := (@giusti_10_7_half_cube_volume R n (W0 r) hr0).1.
have hUH : Q (W0 r) `<=` half by rewrite -eQ=> x [hx _].
have [b hb] : exists b, MH half Fv b.
  destruct hTD.2 as (p0 & a0 & b0 & aa & bb & _ & h0 & _).
  by exists b0.
have [_ [b0 [hb0 _]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb
  half (Q (W0 r)) hUH hUM Fv b hb.1 hb.2.
have hD0 i l j : weak (W0 r) i (entry Fv l j) (entry (Gv i) l j).
  have hU := @giusti_10_3_weak_derivative_restrict R m (Q (W0 r)) (Q r) (Qi (W0 r)) (Qi r) hSub
    1%N (gt_one_coordinate_multiindex i) _ _ (hD2 i l j).
  have ez : entry (Gz i) l j=W i l j by apply: funext=> x; rewrite giusti_10_61_assembled_gradientE.
  have hZ0 : weak (W0 r) i (entry Fz l j) (entry (Gz i) l j) by rewrite ez; exact: (hW i l j).2.
  have h := @giusti_10_32_subtract_weak_derivatives R m (Q (W0 r)) (Qi (W0 r)) 1%N
    (gt_one_coordinate_multiindex i) _ _ _ _ hU hZ0.
  have e0 (P Q0 : X -> H) : entry (fun x => P x-Q0 x) l j = fun x => entry P l j x-entry Q0 l j x.
    apply: funext=> x.
    have hAdd : (P x-Q0 x) (e l)+Q0 x (e l) = P x (e l) by rewrite -hom_addE subrK.
    have eA : (P x-Q0 x) (e l) = P x (e l)-Q0 x (e l) by rewrite -hAdd addrK.
    rewrite eA !ffunE.
    by [].
  by rewrite /Fv /Gv !e0.
have hD1 i := @giusti_10_38_column_square_moment R E m k (mu (Q (W0 r))) (hm (Q (W0 r)))
  (W i) (fun l j => (hW i l j).1).
exists v,z,Fv,Fz,Gv,Gz,b0,d; split; first by move=> x; rewrite /v subrK.
split; first by move=> x; rewrite /Fv subrK.
split; first by move=> i x; rewrite /Gv subrK.
split; first exact: hTD.
split; first exact: hb0.
split; first exact: hD0.
split; first exact: hD1.
split; last exact: hCap.
apply: (measure_integral_graph_equivalent _ hD)=> x t.
rewrite !real_total_integrand_graph.
suff -> : Full Gz x = Wsq W x by [].
apply: eq_bigr=> i _; rewrite elliptic_hom_norm_square.
by apply: eq_bigr=> l _; apply: eq_bigr=> j _; rewrite /Gz giusti_10_61_assembled_gradientE.
Qed.
End BoundaryHessianComparisonSplit.
