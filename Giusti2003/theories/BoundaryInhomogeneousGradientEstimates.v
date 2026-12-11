(** Giusti (2003), section 10.2, equations (10.36)–(10.37).
    Apply the homogeneous decay and oscillation estimates to
    the homogeneous part of the divergence comparison. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerProductUP
  HilbertFormCompactness RealNormUP NormDifferentialUP Hom CurrentMapDifferential
  EuclideanRankOneInner EllipticSystemForms EllipticTestExtension EllipticSymbolOperator SymmetricForms MeasureUP
  MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP TotalScalarLpClosure LatticeL1ApproximationLaws
  RealPower EuclideanBallVolume TopologicalBorel TotalScalarCutoff Bilinear
  ExtendedRealOrderLimit EuclideanCoordinateMetric FieldCoordinateFunctional
  EllipticLegendreSufficiency MeasureIntegralUniqueness EllipticIntegrationByParts RadialHolderExtensionPolar
  SummableRealArithmetic HomCompositionDeterminant FiniteNormMetricPolish
  ClassOneWeakHarmonic MeasureIntegralGraphEquivalence SymmetricOperatorNorm RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundaryZeroExtendedField BoundaryScalarProjectionMoment BoundaryChartZeroTraceTest.
From Giusti2003 Require Import BoundaryTangentialDerivativeIteration BoundarySquareRestriction.
From Giusti2003 Require Import DirichletGradientAssembly.
From Giusti2003 Require Import BoundaryGradientComparisonSplit BoundaryMatchingTraceSubtraction
  BoundaryHalfCubeGradientDecay BoundaryHalfCubeGradientOscillation BoundaryNormalAffineTests
  BoundaryHessianDifferenceMoments BoundaryHessianCentredComparison.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryInhomogeneousGradientEstimates.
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


Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation data f Q0 g phi := (fun x => dotH (f x-Q0) (D phi x)+dotY (g x) (phi x)).
Local Notation Trace u F := (@giusti_10_32_flat_trace R n k u F).
Local Notation mass r := (r*(2*r)^+n).
Local Notation coord f i j := (fun x => f x (e i) j).


Local Notation GH := (inner_norm_real_norm hH).
Variable eta : R.
Local Notation TD s u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => cube (eta^+j*s)) 0%N u F).


Variable M0 : R.
Hypotheses (hMC : 0 < M0) (hEta : 0 < eta) (hEta1 : eta < 1)
  (hA : (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M0%:E)%E).
Local Notation sq F := (fun x => (NH (F x))^+2).
Local Notation err F L := (fun x : X => F x-L).
Local Notation grad := (@giusti_10_25_normal_affine_gradient R n k).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation mean t F avg := (forall i j, I (Q t) (coord F i j) (avg i j*mass t)).

Local Lemma giusti_10_36_nonnegative_moment U (V : X -> H) b : I U (sq V) b -> 0 <= b.
Proof.
move=> hb.
have h := @total_integral_nonnegative R E (mu U) _ _ (hm U) (fun x => sqr_ge0 (NH (V x))) hb.
by move: h; rewrite lee_fin.
Qed.

Theorem giusti_10_36_half_cube_inhomogeneous_gradient_decay :
  exists C : R, 0 <= C /\ forall r t : R, 0 < r -> 0 < t -> t <= r ->
  forall (u g : X -> Y) (F f : X -> H) (Q0 : H) b f0 g0,
    Trace u F -> MH (Q r) F b ->
    MH (Q r) (err f Q0) f0 -> MY (Q r) g g0 ->
    (forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
      I half (fun x => a (F x) (D phi x)) s /\ I half (data f 0 g phi) s) ->
    exists d, I (Q t) (sq F) d /\ d <= C*((t/r)^+m*b+f0+r^+2*g0).
Proof.
have [Cz [hCz hComp]] := @giusti_10_36_half_cube_gradient_comparison_split R n k A c hc hRank eta.
have [Ch [Co [hCh [hCo hDec]]]] := @giusti_10_28_half_cube_gradient_decay R n k A M0 c eta hMC hc hEta hEta1 hA hRank.
pose C1 := 4*Ch.
pose C2 := (4*Ch+2)*Cz.
pose C := C1+C2.
have hC1 : 0 <= C1 := mulr_ge0 (ler0n R 4) hCh.
have hC2 : 0 <= C2 := mulr_ge0 (addr_ge0 hC1 (ler0n R 2)) hCz.
exists C; split; first exact: addr_ge0 hC1 hC2.
move=> r t hr ht htr u g F f Q0 b f0 g0 hTrace hF hf hg hEq.
have hSub := @giusti_10_7_half_cube_nested R n t r htr.
have hUM := (@giusti_10_7_half_cube_volume R n t ht).1.
have [v [z [V [Z [pv [pz [hU [hSum [hTD [hV [hZ [hCap hVcap]]]]]]]]]]]] :=
  @hComp r hr u g F f Q0 b f0 g0 hTrace hF hf hg hEq.
have [_ [bt [hbT _]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb (Q r) (Q t) hSub hUM F b hF.1 hF.2.
have [_ [zt [hzT hzB]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb (Q r) (Q t) hSub hUM Z pz hZ.1 hZ.2.
have [avg [vt [vosc [_ [hvT [_ [hVT _]]]]]]] := @hDec r t hr ht htr v V pv hTD hV.2.
exists bt; split; first exact: hbT.
have h0 := @giusti_10_38_column_square_sum_bound R E m k (mu (Q t)) (hm (Q t))
  F V Z bt vt zt hSum hbT hvT hzT.
apply: le_trans h0 _.
pose P := (t/r)^+m.
pose d := f0+r^+2*g0.
have hP0 : 0 <= t/r := divr_ge0 (ltW ht) (ltW hr).
have hP1 : t/r <= (1:R) by rewrite ler_pdivrMr // mul1r.
have hP : 0 <= P := exprn_ge0 _ hP0.
have hPr : P <= 1 by have h := lerXn2r m hP0 ler01 hP1; rewrite expr1n in h.
have hpz := @giusti_10_36_nonnegative_moment (Q r) Z pz hZ.2.
have hV0 := le_trans hVT (@ler_wpM2l R (Ch*P) (mulr_ge0 hCh hP) _ _ hVcap).
have e0 : Ch*P*(2*(b+pz)) = 2*Ch*(P*b)+2*Ch*(P*pz) by ring.
rewrite e0 in hV0.
have hPz := @ler_wpM2r R pz hpz _ _ hPr.
rewrite mul1r in hPz.
have hBound := @ler_wpM2l R (2:R) (ler0n R 2) _ _ (lerD (le_trans hV0
  (lerD (lexx _) (@ler_wpM2l R (2*Ch) (mulr_ge0 (ler0n R 2) hCh) _ _ (le_trans hPz hCap))))
  (le_trans hzB hCap)).
apply: le_trans hBound _.
have e1 : 2*((2*Ch*(P*b)+2*Ch*(Cz*d))+Cz*d)=C1*(P*b)+C2*d by rewrite /C1 /C2; ring.
rewrite e1 -subr_ge0.
have e2 : C*(P*b+f0+r^+2*g0)-(C1*(P*b)+C2*d)=C2*(P*b)+C1*d by rewrite /C /d; ring.
rewrite e2.
have hb0 := @giusti_10_36_nonnegative_moment (Q r) F b hF.2.
have hf0 := @giusti_10_36_nonnegative_moment (Q r) (err f Q0) f0 hf.2.
have hg0 : 0 <= g0.
  have h := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r)) (fun x => sqr_ge0 (NY (g x))) hg.2.
  by move: h; rewrite lee_fin.
exact: addr_ge0 (mulr_ge0 hC2 (mulr_ge0 hP hb0)) (mulr_ge0 hC1 (addr_ge0 hf0 (mulr_ge0 (sqr_ge0 _) hg0))).
Qed.

Theorem giusti_10_37_half_cube_inhomogeneous_gradient_oscillation :
  exists C : R, 0 <= C /\ forall r t : R, 0 < r -> 0 < t -> t <= r ->
  forall (u g : X -> Y) (F f : X -> H) (Q0 : H) (xi : Y) b d0 f0 g0,
    Trace u F -> MH (Q r) F b -> I (Q r) (sq (err F (grad xi))) d0 ->
    MH (Q r) (err f Q0) f0 -> MY (Q r) g g0 ->
    (forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
      I half (fun x => a (F x) (D phi x)) s /\ I half (data f 0 g phi) s) ->
    exists avg d, mean t F avg /\ I (Q t) (sq (err F (build avg))) d /\
      d <= C*((t/r)^+m.+2*d0+f0+r^+2*g0).
Proof.
have [Cz [hCz hComp]] := @giusti_10_36_half_cube_gradient_comparison_split R n k A c hc hRank eta.
have [Ch [hCh hOsc]] := @giusti_10_29_half_cube_gradient_oscillation R n k A M0 c eta hMC hc hEta hEta1 hA hRank.
pose C1 := 4*Ch.
pose C2 := (4*Ch+2)*Cz.
pose C := C1+C2.
have hC1 : 0 <= C1 := mulr_ge0 (ler0n R 4) hCh.
have hC2 : 0 <= C2 := mulr_ge0 (addr_ge0 hC1 (ler0n R 2)) hCz.
exists C; split; first exact: addr_ge0 hC1 hC2.
move=> r t hr ht htr u g F f Q0 xi b d0 f0 g0 hTrace hF hd0 hf hg hEq.
have hSub := @giusti_10_7_half_cube_nested R n t r htr.
have [hUM hVol] := @giusti_10_7_half_cube_volume R n t ht.
have hmT : mu (Q t) setT = (mass t)%:E by rewrite /measure_restrict setIT hVol.
have hm0 : 0 < mass t := mulr_gt0 ht (exprn_gt0 n (mulr_gt0 (ltr0n R 2) ht)).
have [v [z [V [Z [pv [pz [hU [hSum [hTD [hV [hZ [hCap hVcap]]]]]]]]]]]] :=
  @hComp r hr u g F f Q0 b f0 g0 hTrace hF hf hg hEq.
have [hFT _] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb (Q r) (Q t) hSub hUM F b hF.1 hF.2.
have [_ [zt [hzT hzB]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb (Q r) (Q t) hSub hUM Z pz hZ.1 hZ.2.
have hD x : V x=F x + -Z x by rewrite hSum addrK.
have hZ0 : I (Q r) (sq (fun x => -Z x)) pz.
  apply: (measure_integral_graph_equivalent _ hZ.2)=> x w.
  by rewrite !real_total_integrand_graph inner_normN.
have [vd [hVd hVdB]] := @giusti_10_39_shifted_column_comparison R E m k (mu (Q r)) (hm (Q r))
  V F (fun x => -Z x) (grad xi) d0 pz hD hV.1 hd0 hZ0.
have [avg [vt [hav [hv hVT]]]] := @hOsc r t hr ht htr v V vd hTD xi hVd.
have hv0 : I (Q t) (sq (err V (build avg))) vt.
  apply: (measure_integral_graph_equivalent _ hv)=> x w.
  rewrite !real_total_integrand_graph giusti_10_61_gradient_difference_square pair_bigA.
  by [].
have [av0 [a0 [hAv0 [hI0 hB0]]]] := @giusti_10_39_centred_column_comparison R E m k (mu (Q t)) (hm (Q t))
  (mass t) F V Z avg vt zt hm0 hmT hSum hFT hv0 hzT.
exists av0,a0; split; first exact: hAv0.
split; first exact: hI0.
apply: le_trans hB0 _.
pose P := (t/r)^+m.+2.
pose d := f0+r^+2*g0.
have hP0 : 0 <= t/r := divr_ge0 (ltW ht) (ltW hr).
have hP1 : t/r <= (1:R) by rewrite ler_pdivrMr // mul1r.
have hP : 0 <= P := exprn_ge0 _ hP0.
have hPr : P <= 1 by have h := lerXn2r m.+2 hP0 ler01 hP1; rewrite expr1n in h.
have hpz := @giusti_10_36_nonnegative_moment (Q r) Z pz hZ.2.
have hV0 := le_trans hVT (@ler_wpM2l R (Ch*P) (mulr_ge0 hCh hP) _ _ hVdB).
have e0 : Ch*P*(2*(d0+pz)) = 2*Ch*(P*d0)+2*Ch*(P*pz) by ring.
rewrite e0 in hV0.
have hPz := @ler_wpM2r R pz hpz _ _ hPr.
rewrite mul1r in hPz.
have hBound := @ler_wpM2l R (2:R) (ler0n R 2) _ _ (lerD (le_trans hV0
  (lerD (lexx _) (@ler_wpM2l R (2*Ch) (mulr_ge0 (ler0n R 2) hCh) _ _ (le_trans hPz hCap))))
  (le_trans hzB hCap)).
apply: le_trans hBound _.
have e1 : 2*((2*Ch*(P*d0)+2*Ch*(Cz*d))+Cz*d)=C1*(P*d0)+C2*d by rewrite /C1 /C2; ring.
rewrite e1 -subr_ge0.
have e2 : C*(P*d0+f0+r^+2*g0)-(C1*(P*d0)+C2*d)=C2*(P*d0)+C1*d by rewrite /C /d; ring.
rewrite e2.
have hd00 := @giusti_10_36_nonnegative_moment (Q r) (err F (grad xi)) d0 hd0.
have hf0 := @giusti_10_36_nonnegative_moment (Q r) (err f Q0) f0 hf.2.
have hg0 : 0 <= g0.
  have h := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r)) (fun x => sqr_ge0 (NY (g x))) hg.2.
  by move: h; rewrite lee_fin.
exact: addr_ge0 (mulr_ge0 hC2 (mulr_ge0 hP hd00)) (mulr_ge0 hC1 (addr_ge0 hf0 (mulr_ge0 (sqr_ge0 _) hg0))).
Qed.
End BoundaryInhomogeneousGradientEstimates.
