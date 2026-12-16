(** MK2, Lemma 6.11, p. 19. Select the contracted and
    regularised adjoint tests of Menne 7.8 with almost-everywhere
    convergence and an asymptotically sharp gradient bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom Bilinear CurrentMapDifferential
  EllipticSystemForms EllipticTestExtension SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere
  MeasurableFunctionUP MeasurableNormedFunctionUP PartialFunctionBasic MeasureIntegralUP MeasureConullZeroIntegral
  SummableRealFunctionUP SummableRealNormed TotalScalarLpUP MeasureSubsetIntegral
  ExtendedRealOrderLimit RealErrorOrderLimit ReciprocalSequenceLimits
  BoundedRealFunctionLowerLimit MeasureScalarL1Convergence MeasureConvergentSubsequence
  ScalarNormMetricCompleteness RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundaryZeroExtendedField.
From Menne2012 Require Import AdjointContractionGradient AdjointSummableTests.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletAdjointTests.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (real_norm_metric_space GY).
Local Notation HT := (real_norm_metric_space GH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm0 := (@euclidean_lebesgue_is_measure R m).
Local Notation U := [set x : E | NX (x-(0:E)) < 1].
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hm0 U).
Local Notation M T f := (is_measure_measurable_function Leb (partial_function_total (f : E -> T))).
Local Notation I g a := (is_measure_integral Leb (real_total_integrand g) a%:E).
Local Notation Lim seq a := (extended_order_limit (fun i => (seq i)%:E) a%:E).
Local Notation D S phi := (@current_map_differential R m k S phi).
Local Notation cut f := (giusti_10_1_zero_field U f).

Theorem mk2_6_11_bounded_adjoint_test_sequence (u : X -> Y) (F : X -> H) a b K :
  0 <= K ->
  M YT (cut u) -> M HT (cut F) -> I (fun x => NY (cut u x)) a -> I (fun x => NH (cut F x)) b ->
  @menne_adjoint_has_weak_gradient R m k (cut u) (cut F) ->
  measure_almost_everywhere Leb [set x | NH (cut F x) <= K] ->
  exists (phi : nat -> X -> Y) (B : nat -> R),
    (forall n, is_elliptic_system_test U (phi n)) /\
    (forall n, 0 <= B n <= K+1) /\ Lim B K /\
    (forall n x, U x -> NH (D U (phi n) x) <= B n) /\
    measure_almost_everywhere mu [set x | Lim (fun n => NH (D U (phi n) x-F x)) 0].
Proof.
move=> hK hu hF ha hb hWeak hBound.
have hOff x : 1 < NX (x-(0:E)) -> cut u x=0.
  move=> hx; apply: giusti_10_1_zero_field_off.
  by move=> hxU; move: (lt_trans hx hxU); rewrite ltxx.
pose eps n := (n.+1%:R)^-1 : R.
have heps n : 0 < eps n by rewrite /eps invr_gt0 ltr0n.
have hPick n := @menne_7_8_summable_adjoint_test_approximation R m k 0 1 K a b (cut u) (cut F)
  ltr01 hK hOff hu hF ha hb hWeak hBound (eps n) (heps n).
have [psi hPsi] := choice hPick.
have [c0 hC0] := choice hPsi.
have [c1 hC] := choice hC0.
pose d n x := NH (D setT (psi n) x-cut F x).
have hDN n x : 0 <= d n x := inner_norm_nonnegative hH _.
have hd n : I (d n) (c1 n) := (hC n).2.2.2.1.
have hc n : 0 <= c1 n.
  have h := @total_integral_nonnegative R E Leb (d n) (c1 n)%:E hm0 (hDN n) (hd n).
  by move: h; rewrite lee_fin.
have hLC : Lim c1 0.
  apply: reciprocal_natural_error_limit=> n.
  change (`|c1 n| <= eps n).
  by rewrite (ger0_norm (hc n)); exact: ltW (hC n).2.2.2.2.2.1.
have hAbs n : I (fun x => `|d n x-0|) (c1 n).
  have e0 : (fun x => `|d n x-0|) = d n by apply: funext=> x; rewrite subr0 (ger0_norm (hDN n x)).
  by rewrite e0.
have hConv := @real_total_l1_converges_in_measure R E Leb hm0 d (fun _ => 0) c1 hAbs hLC.
have hD n := @summable_real_function_in_normed_collection R E Leb hm0 (d n) (ex_intro _ (c1 n) (hd n)).
have h0 : I (fun _ : E => 0) 0.
  change (is_measure_integral Leb (real_total_integrand (fun _ : E => 0)) 0).
  apply: (@measure_almost_zero_integral R E Leb hm0 (real_total_integrand (fun _ : E => 0))).
  apply: (@measure_almost_everywhere_mono R E Leb hm0 setT _ _ (measure_almost_everywhere_true hm0))=> x _.
  exact/real_total_integrand_graph.
have hD0 := @summable_real_function_in_normed_collection R E Leb hm0 (fun _ => 0) (ex_intro _ 0 h0).
have [s [hs hS]] := @convergent_in_measure_almost_subsequence R E R^o
  (fun t : R => `|t|) (scalar_absolute_value_norm R) (@scalar_norm_metric_complete R) Leb hm0
  (fun n => total_scalar_function (d n)) (total_scalar_function (fun _ => 0)) hD hD0 hConv.
have hIndex n : (n <= s n)%N.
  elim: n=> [|n hN]; first exact: leq0n.
  exact: leq_ltn_trans hN (hs n).
pose B n := K+eps (s n).
exists (fun n => psi (s n)),B; split; first by move=> n; exact: (hC (s n)).1.
split.
- move=> n; apply/andP; split; first exact: addr_ge0 hK (ltW (heps _)).
  by rewrite /B lerD2l /eps invf_le1 ?ltr0n // ler1n.
split.
- apply: real_error_extended_order_limit=> delta hdelta.
  have [N hN] := (@reciprocal_natural_order_limit R).2 delta%:E ltac:(by rewrite lte_fin).
  exists N=> n hn.
  rewrite /B addrAC subrr add0r (ger0_norm (ltW (heps _))).
  by move: (hN (s n) (leq_trans hn (hIndex n))); rewrite lte_fin.
split; first by move=> n x hx; exact: ((hC (s n)).2.2.2.2.2.2 x hx).
apply: (@restricted_almost_everywhere_iff R E Leb U _).2.
apply: (@measure_almost_everywhere_mono R E Leb hm0 _ _ _ hS)=> x hx hxU.
have h := @total_scalar_limit_locus_order_limit R E (fun n => d (s n)) (fun _ => 0) x hx.
change (Lim (fun n => NH (D U (psi (s n)) x-F x)) 0).
have e0 : (fun n => NH (D U (psi (s n)) x-F x)) = fun n => d (s n) x.
  apply: funext=> i; rewrite /d giusti_10_1_zero_field_on //.
  by rewrite (@elliptic_test_restricted_gradient R m k U (psi (s i)) (hC (s i)).1).1.
have e1 := congr1 (fun seq : nat -> R => fun i => (seq i)%:E) e0.
by rewrite e1.
Qed.

Lemma mk2_6_11_adjoint_paired_gradient_limit (phi : nat -> X -> Y) (F G : X -> H)
    (a : X -> A) (K : R) :
  0 <= K ->
  measure_almost_everywhere mu [set x | (symmetric_operator_norm GH.1 (fun t : R^o => (`|t|)%R) (a x) <= K%:E)%E] ->
  measure_almost_everywhere mu [set x | Lim (fun n => NH (D U (phi n) x-F x)) 0] ->
  measure_almost_everywhere mu [set x |
    Lim (fun n => elliptic_form_value (a x) (D U (phi n) x) (G x)) (elliptic_form_value (a x) (F x) (G x))].
Proof.
move=> hK hA hF.
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ (@measure_almost_everywhere_and R E mu hm _ _ hA hF)).
move=> x [hxA hxF]; apply: real_error_extended_order_limit=> delta hdelta.
pose c := K*NH (G x).
have hc : 0 <= c := mulr_ge0 hK (inner_norm_nonnegative hH _).
have hDen : 0 < 1+c := ltr_wpDr hc ltr01.
have hD : 0 < delta/(1+c) := divr_gt0 hdelta hDen.
have [N hN] := @extended_finite_order_limit_error R _ _ _ hxF hD.
exists N=> n hn.
rewrite -(bilBl (elliptic_form_symmetric_bilinear (a x)).1).
have h := @elliptic_form_value_bound R H NH GH (a x) K hxA (D U (phi n) x-F x) (G x).
rewrite (mulrAC K (NH (D U (phi n) x-F x)) (NH (G x))) -/c in h.
apply: le_lt_trans h _.
have hW : c <= 1+c by rewrite addrC lerDl ler01.
have hB := @ler_wpM2r R (NH (D U (phi n) x-F x)) (inner_norm_nonnegative hH _) _ _ hW.
apply: le_lt_trans hB _.
rewrite mulrC -ltr_pdivlMr //.
by move: (hN n hn); rewrite subr0 (ger0_norm (inner_norm_nonnegative hH _)).
Qed.
End DirichletAdjointTests.
