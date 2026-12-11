(** Federer (1969), 5.2.3, p. 535: averaging the local
    lower bounds for the actual dilated cutoffs gives
    Gårding's inequality with the printed constants. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormRegularity NormDifferentialUP
  GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness EuclideanBallVolume
  CoveringFamilyUP CompactSupportFunctionUP
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext SymmetricForms SymmetricOperatorNorm
  SmoothingKernelUP CurrentMapDifferential
  MeasureUP MeasureIntegralUP ExtendedRealOrderTopology CountablyMeasurableUP CountablyMeasurableFunctions ProductMeasure
  SummableRealFunctionUP EllipticSystemForms EllipticTestGradient EllipticTestLocalization
  EllipticKernelMass EllipticKernelSupport EllipticGardingLocalAverages
  EllipticFrozenCutoffEstimate EllipticFrozenAveraging EllipticGardingAverage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GardingAssembly.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NR := (fun q : R^o => `|q|).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation nu := (product_measure hm hm).
Local Notation alpha := (euclidean_unit_ball_volume R m).
Local Notation int := (fun (g : T -> R) (z : R) =>
  is_measure_integral mu (real_total_integrand g) z%:E).
Variables (theta : X -> Y) (psi : X -> R^o).
Local Notation K := (@real_function_support R NT (fun x => NY (theta x))).
Local Notation Rpsi := (@real_function_support R NT psi).
Local Notation D := (@current_map_differential R m k setT theta).
Local Notation t2 := (fun x : T => NY (theta x) ^+ 2).
Local Notation d2 := (fun x : T => NH (D x) ^+ 2).
Variable A : X -> S_m H R^o 2.
Variables c M C d eps : R.
Local Notation P := (C ^+ 4 * alpha / d).
Local Notation Phi := (fun (b x : T) => elliptic_kernel_cutoff psi eps (x-b)).
Local Notation frozen := (fun b x : T =>
  Phi b x ^+ 2 * elliptic_form_value (A b) (D x) (D x)).
Local Notation weighted := (fun b x : T => Phi b x ^+ 2 * d2 x).
Local Notation B := (fun x : T => elliptic_form_value (A x) (D x) (D x)).
Local Notation ball := (fun b : T => metric_open_ball b eps).

(** Source for [elliptic_garding_inequality_from_kernel]: the
    inequality at the head of Federer 5.2.3, p. 535. The
    product-measurability statements name the actual two
    integrands to which the proof applies Fubini. *)
Theorem elliptic_garding_inequality_from_kernel (u s w : R) :
  is_elliptic_system_test setT theta ->
  norm_class_all_orders GX GR setT psi ->
  @compact NT Rpsi -> Rpsi `<=` [set x | NX x < 1] ->
  is_smoothing_kernel (fun x => psi x ^+ 2) ->
  0 < C -> 0 <= M -> 0 < d -> d < C ^+ 2 * alpha -> 0 < eps ->
  (forall x, `|psi x| <= C) ->
  (forall x y, `|psi x-psi y| <= C * NX (x-y)) ->
  (forall b, is_strong_ellipticity_bound (A b) c) ->
  (forall b, (symmetric_operator_norm GH.1 NR (A b) <= M%:E)%E) ->
  (forall b x, K x -> ball b x ->
    (symmetric_operator_norm GH.1 NR (A b - A x)%R <= d%:E)%E) ->
  int t2 u -> int d2 s -> int B w ->
  is_countably_measure_measurable_function nu (0%E : extended_real_line R)
    (real_total_integrand (fun p : T * T => frozen p.1 p.2)) ->
  is_countably_measure_measurable_function nu (0%E : extended_real_line R)
    (real_total_integrand (fun p : T * T => weighted p.1 p.2)) ->
  w + (c+M) * 2 * alpha * P * eps^-1 ^+ 2 * u >=
    (c - (c+M+1)*d) * s.
Proof.
move=> hTest hPsi hK hSupp hKernel hC hM hd hdC he hAmp hLip hStrong hBound hOsc
  hu hs hw hFrozen hWeighted.
have [hKt [_ hTheta0]] := @elliptic_test_actual_support R m k theta setT hTest.
have hKti := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hKt.
change (@compact T ((fun x : X => x) @` K)) in hKti.
rewrite image_id in hKti.
have hGrad0 := @elliptic_test_gradient_support R m k theta K hKti hTheta0.
have hpAlpha := (euclidean_unit_ball_volumeE R m).2.
have hP : 0 < P by rewrite divr_gt0 // mulr_gt0 // exprn_gt0.
have hCP : C ^+ 2 <= P.
  rewrite ler_pdivlMr //.
  have h := ler_wpM2l (sqr_ge0 C) (ltW hdC).
  have heq : C ^+ 2 * (C ^+ 2 * alpha) = C ^+ 4 * alpha by ring.
  by rewrite heq in h.
pose delta := alpha^-1 * d.
have hDel : C ^+ 4 = P * delta.
  have hA : alpha * alpha^-1 = 1 by rewrite mulfV // gt_eqF.
  have hD : d * d^-1 = 1 by rewrite mulfV // gt_eqF.
  have hE : P * delta = C ^+ 4 * (alpha * alpha^-1) * (d * d^-1) by rewrite /delta; ring.
  by rewrite hE hA hD !mulr1.
pose q := Num.sqrt ((eps ^+ m)^-1).
have hq : 0 <= q := sqrtr_ge0 _.
have hq2 : q ^+ 2 = (eps ^+ m)^-1.
  have hPow : 0 <= eps ^+ m := @exprn_ge0 R m eps (ltW he).
  by rewrite /q sqr_sqrtr // invr_ge0.
have hRadius b : ball b = [set x : T | NX (x-b) < eps].
  apply: funext=> x; apply: propext.
  change ((mdist b x < eps) <-> (NX (x-b) < eps)).
  by rewrite inner_metric_distanceE -opprB inner_normN.
have hLocSupp b := @elliptic_kernel_translate_support R m psi b eps he hK hSupp.
have hMass x := @elliptic_kernel_cutoff_mass_in_centres R m psi eps x he hKernel.
have hOsc' (b x : T) : Phi b x != 0 -> D x != 0 ->
    (symmetric_operator_norm GH.1 NR (A b - A x)%R <= d%:E)%E.
  move=> hphi hdx.
  have hx : K x.
    case: (pselect (K x))=> // hNo.
    by move: hdx; rewrite (hGrad0 x hNo) eqxx.
  have hbSupp : @real_function_support R NT (Phi b) x.
    case: (pselect (@real_function_support R NT (Phi b) x))=> // hNo.
    have hZ := @real_function_zero_off_support R NT (Phi b) x hNo.
    by move: hphi; rewrite hZ eqxx.
  have hb : ball b x.
    rewrite hRadius; exact: (hLocSupp b).2 x hbSupp.
  exact: hOsc b x hx hb.
have [w' [hW' [hS' hUpper]]] := @elliptic_frozen_average_upper_bound R T H NH GH
  mu hm A D Phi M d w s hMass hBound hOsc' hs hw hWeighted hFrozen.
have [fa [ga [hFa [hGa hE]]]] := @elliptic_garding_local_error_average R m eps he
  t2 d2 u s P d (fun _ => sqr_ge0 _) (fun _ => sqr_ge0 _) hu hs.
pose err b := (eps ^+ m)^-1 *
  (2 * P * eps^-1 ^+ 2 * fa b + alpha^-1 * d * ga b).
have hLocal b : exists v z : R, int (frozen b) v /\ int (weighted b) z /\
    c * z - (c+M)*err b <= v.
  have [hBComp hBSupp] := hLocSupp b.
  have hB : @real_function_support R NT (Phi b) `<=` ball b.
    by rewrite hRadius.
  have hCSmooth := @elliptic_kernel_translate_smooth R m psi b eps hPsi.
  have hCAmp (x : X) : `|Phi b x| <= C * q.
    change (is_true (`|q * psi (eps^-1 *: (x-b))| <= C*q)).
    rewrite normrM (ger0_norm hq) (mulrC C q).
    exact (ler_wpM2l hq (hAmp (eps^-1 *: (x-b)))).
  have hSlope (x : X) (F : Hom X R^o) :
      has_norm_differential NX NR setT (Phi b) x F ->
      forall v, `|F v| <= C * q * eps^-1 * NX v.
    move=> hF v.
    rewrite (mulrC C q).
    exact: (@elliptic_kernel_translate_differential_bound R m psi b eps he C x F hLip hF v).
  have [v [z [hv [hz hLe]]]] := @elliptic_frozen_cutoff_lower_bound R m k theta (Phi b)
    (ball b) C q eps P delta (A b) c M (fa b) (ga b) hTest hCSmooth hBComp hB
    (ltW hC) hq he hP hCP hDel hCAmp hSlope (hStrong b) (hBound b) hM (hFa b) (hGa b).
  exists v,z; split=> //; split=> //.
  by rewrite /err hq2 /delta in hLe.
have hFinal := @elliptic_garding_from_averaged_energy R T mu hm frozen weighted err
  w w' c M d P alpha eps u s hW' hS' hE hLocal hUpper.
exact hFinal.
Qed.
End GardingAssembly.
