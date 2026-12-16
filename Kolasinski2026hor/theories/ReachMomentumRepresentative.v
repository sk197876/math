(** MK2, Corollary 3.17, equation (reach:energy).
    Each scalar component of the momentum differs by a
    constant from the primitive of its weak derivative.
    Use endpoint-vanishing Lipschitz variations and
    integration of the derivative of a product. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import RealNormUP NormMetric RealMetricBackground SegmentAverage NormMetricScaleContinuity
  LebesgueScalarMeasure EuclideanLebesgueBoxes PartialFunctionBasic
  BVCurveMeasurable BorelFunctionBasic MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  RestrictedIntegralIdentity RestrictedFunctionMeasurability
  MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  TotalScalarMeasurability TotalScalarLpUP RealCurveDerivativeUP RealCurvePolynomialDerivatives
  ProbabilityConstantIntegral SummableIncreasingLimits.
From MK2 Require Import ReachScalarPrimitive ReachContinuousVelocity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachMomentumRepresentative.
Variable R : realType.
Local Notation U := (real_line_metric R).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hmu := (@lebesgue_scalar_is_measure R).
Local Notation B := (`[0,1] : set U).
Local Notation nu := (measure_restrict mu B).
Local Notation hn := (measure_restrict_is_measure hmu B).
Local Notation Integral f a := (is_measure_integral nu (real_total_integrand f) a%:E).
Local Notation AE P := (measure_almost_everywhere_on mu B P).
Local Notation Meas f := (@is_measure_measurable_function R U
  [the topologicalType of real_norm_metric_space (@scalar_absolute_value_norm R)]
  mu (total_scalar_function f)).
Local Notation Lip f L := (forall s t : U, `|f s-f t| <= L * `|s-t|).

Theorem mk2_momentum_has_lipschitz_representative (P H : U -> R) M :
  0<=M ->
  Meas P ->
  Meas H ->
  AE [set t | `|P t|<=M] -> AE [set t | `|H t|<=M] ->
  (forall phi dPhi : U->R, forall C : R, 0<=C -> Lip phi C ->
    phi 0=0 -> phi 1=0 -> (forall t, phi (segment_clamp t)=phi t) ->
    Meas dPhi ->
    AE [set t | has_real_curve_derivative phi t (dPhi t)] ->
    Integral (fun t=>P t * dPhi t+H t * phi t) 0) ->
  exists Q : U -> R, Lip Q M /\
    (forall t, Q (segment_clamp t)=Q t) /\
    AE [set t | P t=Q t] /\
    AE [set t | has_real_curve_derivative Q t (H t)].
Proof.
move=> hM hP hH hPBound hHBound hWeak.
have hB := @lebesgue_scalar_segment_measurable R 0 1.
have hMass : nu setT = 1%E.
  by rewrite /measure_restrict setIT lebesgue_scalar_segment ?subr0 ?ler01.
have hIff p z := @restricted_integral_zero_extension_iff R U mu hmu B p z hB.
have hOne : 0<= (1:R) <=1 by rewrite ler01 lexx.
have clampBound (g:U->R) C : 0<=C -> Lip g C ->
    g 0=0 -> (forall t, g (segment_clamp t)=g t) -> forall t, `|g t|<=C.
  move=> hC hLip h0 hClamp t.
  have /andP [ht0 ht1] := segment_clamp_range t.
  have h := hLip (segment_clamp t) 0.
  rewrite hClamp h0 !subr0 (ger0_norm ht0) in h.
  by apply: le_trans h _; rewrite -{2}(mulr1 C) (ler_wpM2l hC).
have [F [hFL [_ [hF0 [hFC hD]]]]] := mk2_bounded_scalar_primitive hM hH hHBound.
have hFBound := clampBound F M hM hFL hF0 hFC.
have hFContinuous : continuous (F : U -> U).
  exact: (@metric_fixed_lipschitz_continuous R U U F M hM hFL).
have hFMeas : Meas F.
  apply: (@real_total_scalar_measurable R U mu hmu F).
  exact (@borel_map_measure_measurable R [the topologicalType of U] [the topologicalType of U]
    mu F hmu (lebesgue_scalar_borel_regular R) (continuous_borel_function hFContinuous)).
pose A t := P t-F t.
have hAMeas : Meas A.
  apply: (@total_scalar_continuous_binary_operation R U mu hmu P F
    (fun p:U * U=>p.1-p.2) _ hP hFMeas).
  change (continuous (fun p : R^o * R^o => p.1-p.2)).
  move=> p; apply: cvgB; [exact: cvg_fst|exact: cvg_snd].
have hABound : AE [set t | `|A t|<=M+M].
  apply: (measure_almost_everywhere_mono hn _ hPBound)=> t ht.
  exact: (le_trans (ler_normB (P t) (F t)) (lerD ht (hFBound t))).
have hMM : 0<=M+M by rewrite addr_ge0.
have [G [_ [hGI _]]] := mk2_bounded_scalar_primitive hMM hAMeas hABound.
pose k := G 1.
have hAInt : Integral A k := (hIff _ _).2 (hGI _ hOne).
pose E t := A t-k.
have hKm : Meas E.
  apply: (@total_scalar_continuous_operation R U mu hmu A (fun x:U=>x-k) _ hAMeas).
  change (continuous (fun x:R^o=>x-k)).
  move=> x; apply: cvgB; [exact: cvg_id|exact: cvg_cst].
have hC : 0 <= M+M+`|k| by rewrite addr_ge0 ?normr_ge0.
have hEBound : AE [set t | `|E t|<=M+M+`|k|].
  apply: (measure_almost_everywhere_mono hn _ hABound)=> t ht.
  exact: (le_trans (ler_normB (A t) k) (lerD ht (lexx _))).
have [phi [hPhi [hPhiI [hPhi0 [hPhiC hDPhi]]]]] :=
  mk2_bounded_scalar_primitive hC hKm hEBound.
have hK : Integral (fun _:U=>k) k.
  have hi := @probability_constant_integral R U nu hn k hMass.
  by apply: (measure_integral_graph_equivalent _ hi)=> t z; rewrite real_total_integrand_graph.
have hEInt := real_total_integral_subtract hn hAInt hK.
rewrite subrr in hEInt.
have hPhi1 : phi 1=0.
  exact: EFin_inj (measure_integral_unique ((hIff _ _).2 (hPhiI _ hOne)) hEInt).
have hVar := hWeak phi E _ hC hPhi hPhi0 hPhi1 hPhiC hKm hDPhi.
have hPhiBound := clampBound phi _ hC hPhi hPhi0 hPhiC.
pose C := M * (M+M+`|k|)+(M+M+`|k|) * M.
have hC0 : 0<=C by rewrite /C addr_ge0 ?mulr_ge0.
have hProdLip : Lip (fun t=>F t * phi t) C.
  move=> s t.
  have -> : F s * phi s-F t * phi t=(F s-F t) * phi s+F t * (phi s-phi t) by ring.
  apply: le_trans (ler_normD _ _) _.
  rewrite !normrM.
  have h1 := ler_pM (normr_ge0 (F s-F t)) (normr_ge0 (phi s))
    (hFL s t) (hPhiBound s).
  have h2 := ler_pM (normr_ge0 (F t)) (normr_ge0 (phi s-phi t))
    (hFBound t) (hPhi s t).
  apply: le_trans (lerD h1 h2) _.
  suff -> : M * `|s-t| * (M+M+`|k|) + M * ((M+M+`|k|) * `|s-t|) = C * `|s-t| by [].
  by rewrite /C; ring.
have hProdDer : AE [set t | has_real_curve_derivative
    (fun x=>F x * phi x) t (H t * phi t+F t * E t)].
  have hBoth := measure_almost_everywhere_and hn hD hDPhi.
  apply: (measure_almost_everywhere_mono hn _ hBoth)=> t [h1 h2].
  exact: real_curve_derivative_product h1 h2.
have hProdI := mk2_lipschitz_curve_integral_of_velocity hC0 hProdLip (@ltr01 R) hProdDer.
rewrite hPhi0 hPhi1 !mulr0 subrr in hProdI.
have hSub := real_total_integral_subtract hn hVar ((hIff _ _).2 hProdI).
rewrite subrr in hSub.
have hId : (fun t=>P t * E t+H t * phi t-(H t * phi t+F t * E t)) = (fun t=>A t * E t).
  by apply: funext=> t; rewrite /A; ring.
rewrite hId in hSub.
have hScale := real_total_integral_scale hn k hEInt.
rewrite mulr0 in hScale.
have hSq := real_total_integral_subtract hn hSub hScale.
rewrite subrr in hSq.
have hSqE : (fun t=>A t * E t-k * E t)=(fun t=>(E t)^+2).
  by apply: funext=> t; rewrite /E; ring.
rewrite hSqE in hSq.
have hNonnegative t : 0 <= (E t)^+2 := sqr_ge0 _.
have hAEN : measure_almost_everywhere nu [set t | 0 <= (E t)^+2].
  by apply: (measure_almost_everywhere_mono hn _ (measure_almost_everywhere_true hn));
    move=> t _; apply: hNonnegative.
have hZero := summable_total_nonnegative_zero_almost hn hSq hAEN.
exists (fun t=>F t+k); split.
- by move=> s t; rewrite opprD addrACA subrr addr0; exact: hFL.
- split; first by move=> t; rewrite hFC.
  split.
  + apply: (measure_almost_everywhere_mono hn _ hZero)=> t ht.
    have hSq0 : (E t)^+2=0 := ht.
    have hEt : E t=0.
      by move/eqP: hSq0; rewrite expf_eq0 /=; move/eqP.
    change (P t-F t-k=0) in hEt.
    change (P t=F t+k); lra.
  + apply: (measure_almost_everywhere_mono hn _ hD)=> t hD'.
    move=> e he; have [d [hd hDiff]] := hD' e he.
    exists d; split=> // s hs.
    by rewrite opprD addrACA subrr addr0; exact: hDiff s hs.
Qed.
End ReachMomentumRepresentative.
