(** MK2, Corollary 3.17, equation (reach:energy).
    Use the shortest path and the actual graph energy
    of its endpoint-fixing variations to obtain the
    weak momentum equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric EuclideanHomOperator
  NormDifferentialUP RealMetricBackground CurveVariationUP LipschitzUP NormedCurveDerivativeUP RealCurveDerivativeUP EuclideanLebesgueBoxes
  LebesgueScalarMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence SummableRealFunctionUP ProbabilityConstantIntegral.
From MK2 Require Import ReachCompactPaths ReachGraphCharts ReachGraphMetric
  ReachGraphCompetitorVariation ReachGraphPathEnergy ReachGraphVelocityVariation
  ReachGraphEnergyBounds ReachGraphEnergyVariation ReachStationaryIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphWeakEquation.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation B := (Hom V V).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation NB := (@euclidean_operator_norm R m m).
Local Notation E := (inner_metric_space hX).
Local Notation U := (real_line_metric R).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation G := (@mk2_graph_metric R m q).
Local Notation IP := (@euclidean_inner_product R m).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hmu := (@lebesgue_scalar_is_measure R).
Local Notation I := (`[0,1] : set U).
Local Notation nu := (measure_restrict mu I).
Local Notation hn := (measure_restrict_is_measure hmu I).
Local Notation Integral F z := (is_measure_integral nu (real_total_integrand F) z%:E).
Local Notation AE F := (measure_almost_everywhere_on mu I F).

Theorem mk2_shortest_graph_weak_energy_equation
    (A : set V) (f : V -> W) (D : V -> Hom V W) (DG : V -> Hom V B)
    (a : V) (r d gamma C H L : R) (u v eta w : U -> V) :
  let J := [set x : V | NV (x-a)<r] in
  let K : set E := Iota f @` [set x : V | NV (x-a)<=r] in
  let c (t : U) : E := Iota f (u t) in
  let g x := G (D x) in
  let firstVariation t := IP (w t) (g (u t) (v t))+IP (v t) (DG (u t) (eta t) (v t))/2 in
  0<=d -> d<r -> 0<=C -> 0<=gamma -> 0<=H -> 0<=L -> J `<=` A ->
  (forall z, A z -> has_norm_differential NV NW A f z (D z)) ->
  (forall z, A z -> has_norm_differential NV NB A g z (DG z)) ->
  (forall z, J z -> forall y, NW (D z y)<=gamma*NV y) ->
  (forall z, J z -> NB (g z)<=H) ->
  (forall x y, J x -> J y -> NB (g x-g y)<=L*NV (x-y)) ->
  (forall t, NV (u t-a)<=d) ->
  (forall s t, NV (u s-u t)<=d*`|s-t|) ->
  mk2_compact_path_family K d c ->
  fine (curve_variation c 0 1)=d ->
  (forall M (z : U -> E), 0<=M -> mk2_compact_path_family K M z ->
    z 0=c 0 -> z 1=c 1 -> d<=fine (curve_variation z 0 1)) ->
  eta 0=0 -> eta 1=0 ->
  (forall t, NV (eta t)<=C) ->
  (forall s t, NV (eta s-eta t)<=C*`|s-t|) ->
  AE [set t | has_normed_curve_derivative NV u t (v t) /\ NV (v t)<=d] ->
  AE [set t | has_normed_curve_derivative NV eta t (w t) /\ NV (w t)<=C] ->
  (exists b, Integral firstVariation b) ->
  Integral firstVariation 0.
Proof.
move=> J K c g F hd hdr hC hGamma hH hL hJA hD hG hGrad hG0 hG1
  hRun hLip hc hLen hMin hEta0 hEta1 hEta hEtaLip hv hw [b hF].
have hInside t : J (u t) := le_lt_trans (hRun t) hdr.
have hV : AE [set t | A (u t) /\ has_normed_curve_derivative NV u t (v t)].
  by apply: (measure_almost_everywhere_mono hn _ hv)=> t [hDt _]; split; [apply: hJA; apply: hInside|].
have hLipC : @is_metric_lipschitz_bound R [the metricType R of U] [the metricType R of E]
    setT c d by split=> // s t _ _; exact: hc.2.
have hBase := @mk2_graph_energy_minimiser R m q A f D u v d hLipC hLen hD hV.
have [r0 [hr0 [hr1 hSmall]]] := @mk2_graph_small_variations R m q A f D a r d gamma C u eta
  hd hdr hC hGamma (fun z hz=>hD z (hJA z hz)) hGrad
  hRun hLip hEta0 hEta1 hEta hEtaLip.
pose P s t := IP (v t+s*:w t) (g (u t+s*:eta t) (v t+s*:w t))/2.
have hChoice s : exists e : R, `|s| < r0 -> Integral (P s) e /\ d^+2/2<=e.
  case: (pselect (`|s|<r0))=> [hs|hs]; last by exists 0=> h; exfalso; exact: hs h.
  have [hRange [h0 [h1 hSlice]]] := hSmall s hs.
  pose C' := Num.sqrt (1+gamma^+2)*(d+`|s|*C).
  pose z (t : U) : E := Iota f (u t+s*:eta t).
  have hC' : 0<=C' by rewrite /C' mulr_ge0 ?sqrtr_ge0 ?addr_ge0 ?mulr_ge0 ?normr_ge0.
  have hZ : @is_metric_lipschitz_bound R [the metricType R of U] [the metricType R of E] setT z C'.
    by split=> // x y _ _; exact: hSlice.2.
  have hBoth := measure_almost_everywhere_and hn hv hw.
  have hVeo : AE [set t | A (u t+s*:eta t) /\
      has_normed_curve_derivative NV (fun x=>u x+s*:eta x) t (v t+s*:w t)].
    apply: (measure_almost_everywhere_mono hn _ hBoth)=> t [[hUt _] [hWt _]].
    by split; [exact: hJA _ (hRange t)|exact: mk2_affine_path_velocity hUt hWt].
  have [e [hE hEB]] := @mk2_graph_energy_competitor R m q A f D
    (fun x=>u x+s*:eta x) (fun x=>v x+s*:w x) C' hZ hD hVeo.
  have hShort := hMin C' z hC' hSlice h0 h1.
  exists e=> _; split; first exact hE.
  apply: le_trans _ hEB.
  have hPow : d^+2 <= (fine (curve_variation z 0 1))^+2.
    by rewrite ler_pXn2r ?nnegrE ?hd ?(le_trans hd hShort).
  have hi : 0<=(2:R)^-1 by rewrite invr_ge0 ler0n.
  have hIneq := ler_wpM2r hi hPow.
  exact hIneq.
have [Eint hEint] := choice hChoice.
have hZero : `|0 : R|<r0 by rewrite normr0.
have hBaseEq : P 0=(fun t=>IP (v t) (g (u t) (v t))/2).
  by apply: funext=> t; rewrite /P !scale0r !addr0.
have hBase' : Integral (P 0) (d^+2/2) by rewrite hBaseEq.
have hE0 := EFin_inj (measure_integral_unique (hEint _ hZero).1 hBase').
have hJ s (hs : `|s|<r0) : Eint 0<=Eint s /\ Integral (P s) (Eint s).
  by rewrite hE0; have [h1 h2] := hEint s hs.
pose M := d+C.
have hM : 0<=M by rewrite /M addr_ge0.
pose H0 := (4*L*M^+3+3*H*M^+2)/2.
have hMass : nu setT = 1%E.
  by rewrite /measure_restrict setIT lebesgue_scalar_segment ?subr0 ?ler01.
have hH0 : is_measure_summable nu (real_total_integrand (fun _=>H0)).
  exists H0.
  have hI := @probability_constant_integral R U nu hn H0 hMass.
  by apply: (measure_integral_graph_equivalent _ hI)=> t z; rewrite real_total_integrand_graph.
have hAE : measure_almost_everywhere nu [set t |
    has_real_curve_derivative (fun s=>P s t) 0 (F t) /\
    forall s, 0<`|s|<r0 -> `|(P s t-P 0 t)/s|<=H0].
  apply: (measure_almost_everywhere_mono hn _ (measure_almost_everywhere_and hn hv hw)).
  move=> t [[_ hvM] [_ hwM]]; split.
  - exact (@mk2_graph_energy_integrand_derivative R m q A D (u t) (eta t) (v t) (w t)
      (DG (u t)) (hG _ (hJA _ (hInside t)))).
  - move=> s /andP [hs0 hs].
    have [hRange _] := hSmall s hs.
    have hS : 0<`|s|<=1 by rewrite hs0 (le_trans (ltW hs) hr1).
    have hdM : d<=M by rewrite /M lerDl.
    have hCM : C<=M by rewrite /M lerDr.
    have huM : NV (eta t)<=M := le_trans (hEta t) hCM.
    have hvM' : NV (v t)<=M := le_trans hvM hdM.
    have hwM' : NV (w t)<=M := le_trans hwM hCM.
    have hDiff := hG1 _ _ (hRange t) (hInside t).
    have hSubtract : u t+s*:eta t-u t=s*:eta t by rewrite [u t+s*:eta t]addrC addrK.
    rewrite hSubtract in hDiff.
    rewrite hBaseEq /P.
    exact (@mk2_graph_energy_quotient_bound R m g (u t) (eta t) (v t) (w t)
      s H L M hH hL hM huM hvM' hwM' hS
      (hG0 _ (hInside t)) hDiff).
have he := @mk2_stationary_integral R U nu hn P Eint F (fun _=>H0) b r0
  hr0 hJ hF hH0 hAE.
by rewrite he in hF.
Qed.
End ReachGraphWeakEquation.
