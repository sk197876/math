(** Federer (1969), 5.2.3, p. 535: one localized compact
    test gives the frozen-coefficient lower bound. The
    product-rule error has the finite local square bound
    used in the subsequent average over centres. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP RealSeminormDifference NormMetric
  GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness NormRegularity NormClassOneUP
  NormClassZeroArithmetic NormClassZeroScalarProduct NormClassZeroBilinear NormBoundedBilinearUP
  NormOpenDomainLaws NormDifferentialUP
  CurrentMapDifferential SmoothCompactSet CompactSupportFunctionUP NormCompactScalarSummability
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureIntegralUP RealSubsetIntegralGraph TotalScalarCutoff SummableRealFunctionUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticTestGradient
  EllipticTestLocalization EllipticCompactEnergy EllipticLocalizedCoercivity EllipticLocalizationError.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_field_length_continuous]: the
    lengths in the local error estimate of Federer 5.2.3,
    p. 535, are continuous by the norm triangle inequality. *)
Local Lemma elliptic_field_length_continuous (R : realType) (X Y : lmodType R)
    (NX : X -> R) (N : Y -> R) (hN : is_real_norm N) (f : X -> Y) :
  norm_class_zero NX N setT f ->
  norm_class_zero NX (fun z : R^o => `|z|) setT (fun x => N (f x)).
Proof.
move=> hf x hx.
have [hX hF] := hf x hx; split=> // e he.
have [d [hd hD]] := hF e he; exists d; split=> // z hz hSmall.
exact: le_lt_trans (real_seminorm_absolute_difference hN.1 _ _) (hD z hz hSmall).
Qed.

Section FrozenCutoffEstimate.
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
Local Notation NR := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation int := (fun (g : T -> R) (z : R) =>
  is_measure_integral mu (real_total_integrand g) z%:E).
Variables (theta : X -> Y) (phi : X -> R^o).
Variable S : set T.
Local Notation Kt := (@real_function_support R NT (fun x => NY (theta x))).
Local Notation Kp := (@real_function_support R NT phi).
Local Notation D := (@current_map_differential R m k setT theta).
Local Notation sqTheta := (fun x : T => NY (theta x) ^+ 2).
Local Notation sqGrad := (fun x : T => NH (D x) ^+ 2).
Variables C q eps P delta : R.
Local Notation L := (C * q * eps^-1).
Variables A : S_m H R^o 2.
Variables c M : R.
Local Notation B := (elliptic_form_value A).

(** Source for [elliptic_frozen_cutoff_lower_bound]: the
    localized frozen-energy bound immediately before the
    final average in Federer 5.2.3, p. 535. *)
Theorem elliptic_frozen_cutoff_lower_bound (a s : R) :
  is_elliptic_system_test setT theta -> norm_class_all_orders GX GR setT phi ->
  @compact NT Kp -> Kp `<=` S ->
  0 <= C -> 0 <= q -> 0 < eps -> 0 < P -> C ^+ 2 <= P -> C ^+ 4 = P * delta ->
  (forall x, `|phi x| <= C * q) ->
  (forall x (Dphi : Hom X R^o), has_norm_differential NX NR setT phi x Dphi ->
    forall v, `|Dphi v| <= L * NX v) ->
  is_strong_ellipticity_bound A c ->
  (symmetric_operator_norm GH.1 (fun r : R^o => (`|r|)%R) A <= M%:E)%E ->
  0 <= M ->
  int (total_scalar_cutoff S sqTheta) a -> int (total_scalar_cutoff S sqGrad) s ->
  exists w z : R,
    int (fun x => phi x ^+ 2 * B (D x) (D x)) w /\
    int (fun x => phi x ^+ 2 * sqGrad x) z /\
    c * z - (c+M) * (q ^+ 2 * (2 * P * eps^-1 ^+ 2 * a + delta * s)) <= w.
Proof.
move=> hTest hPhi hKp hKS hC hq he hP hCP hCPD hAmp hSlope hStrong hM hM0 ha hs.
have [hKt [_ hTOff]] := @elliptic_test_actual_support R m k theta setT hTest.
have hInv : 0 <= eps^-1 by rewrite invr_ge0; exact: ltW he.
have hL : 0 <= L := mulr_ge0 (mulr_ge0 hC hq) hInv.
have [hF [u [hEq [hUB hU0]]]] :=
  @elliptic_localized_test_and_gradient R m k theta phi hPhi hTest L hKp hL hSlope.
pose Df := @current_map_differential R m k setT (fun x => phi x *: theta x).
have hD := elliptic_gradient_hilbert_continuous (hTest.1 1%N).
have hDf := elliptic_gradient_hilbert_continuous (hF.1 1%N).
have hScalar := norm_class_continuous (hPhi 0%N).
have hU : norm_class_zero NX NH setT u.
  have h := norm_class_zero_subtract GH hDf
    (@norm_class_zero_scalar_product R X H NX NH GH setT phi D hScalar hD).
  have heq : (fun x => Df x - phi x *: D x) = u.
    by apply: funext=> x; rewrite /Df hEq addrK.
  by rewrite -heq.
pose hm := euclidean_lebesgue_is_measure R m.
pose K := @Build_smooth_compact_set R X NX GX setT Kt (fun _ _ => Logic.I) hKt.
have hSummable v :=
  @norm_compact_scalar_summable R X NX GX mu hm
    (@euclidean_distribution_measure_borel R m) (@euclidean_distribution_measure_compact_finite R m)
    K v.
have hDOff : forall x, ~ Kt x -> D x = 0.
  have hKinner := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hKt.
  change (@compact T ((fun x : X => x) @` Kt)) in hKinner.
  rewrite image_id in hKinner.
  exact: (@elliptic_test_gradient_support R m k theta Kt hKinner hTOff).
have hBC := @norm_class_zero_bilinear R X H H R^o NX NH NH NR GH GH GR B
  (elliptic_constant_form_bilinear_bound A) setT D D hD hD.
have hMul (f g : X -> R) :
    norm_class_zero NX NR setT f -> norm_class_zero NX NR setT g ->
    norm_class_zero NX NR setT (fun x => f x * g x) :=
  @norm_class_zero_scalar_product R X R^o NX NR GR setT f g.
have hSq (f : X -> R) :
    norm_class_zero NX NR setT f -> norm_class_zero NX NR setT (fun x => f x ^+ 2).
  move=> h.
  have hE : (fun x => f x ^+ 2) = (fun x => f x * f x)
    by apply: funext=> x; rewrite expr2.
  by rewrite hE; exact: (@hMul f f h h).
have hPhiSq := @hSq phi hScalar.
have hND := @elliptic_field_length_continuous R X H NX NH GH D hD.
have hNU := @elliptic_field_length_continuous R X H NX NH GH u hU.
have hAbs := @elliptic_field_length_continuous R X R^o NX NR GR phi hScalar.
have hAbs2 := norm_class_zero_scale GR 2 hAbs.
have hwCont := @hMul _ _ hPhiSq hBC.
have hzCont := @hMul _ _ hPhiSq (@hSq _ hND).
have hw0 x : ~ Kt x -> phi x ^+ 2 * B (D x) (D x) = 0.
  by move=> hx; rewrite (hDOff x hx) (bil0l (elliptic_form_symmetric_bilinear A).1) mulr0.
have hz0 x : ~ Kt x -> phi x ^+ 2 * sqGrad x = 0.
  by move=> hx; rewrite (hDOff x hx) inner_norm0 expr0n // mulr0.
have [w hw] := hSummable _ hwCont hw0.
have [z hz] := hSummable _ hzCont hz0.
pose err x := NH (u x) ^+ 2 + 2 * `|phi x| * NH (u x) * NH (D x).
have hErrCont : norm_class_zero NX NR setT err.
  apply: (@norm_class_zero_add R X R^o NX NR GR setT); first exact: (@hSq _ hNU).
  exact (@hMul _ _ (@hMul _ _ hAbs2 hNU) hND).
have hErr0 x : ~ Kt x -> err x = 0.
  move=> hx; have hxBoth : ~ (Kt `&` Kp) x by move=> [ht _]; exact: hx ht.
  by rewrite /err (hU0 x hxBoth) inner_norm0 expr0n // !mulr0 !mul0r addr0.
have [v hv] := hSummable err hErrCont hErr0.
have [hc hCoercive] := hStrong.
have [j [g [hj [hg hJG]]]] := hCoercive _ hF.
have hWhole f j := @real_subset_integral_total R T mu setT f f j%:E
  (fun _ _ => erefl _) (fun _ h => False_rect _ (h Logic.I)).
have hDj := (hWhole _ _).1 hj.
have hDg := (hWhole _ _).1 hg.
have hGradEq : Df = (fun x => u x + phi x *: D x).
  apply: funext=> x; exact: hEq.
change (int (fun x => B (Df x) (Df x)) j) in hDj.
change (int (fun x => NH (Df x) ^+ 2) g) in hDg.
rewrite hGradEq in hDj hDg.
have hCoer := @elliptic_localized_coercivity R T H (@euclidean_hom_inner_product R m k)
  hH mu hm A phi u D M c j w v g z (ltW hc) hM hDj hw hv hDg hz hJG.
pose U (x : T) := total_scalar_cutoff S (fun y => NY (theta y)) x.
pose V (x : T) := total_scalar_cutoff S (fun y => NH (D y)) x.
have hUSq : (fun x => U x ^+ 2) = total_scalar_cutoff S sqTheta.
  apply: funext=> x; case: (pselect (S x))=> hx.
  - by rewrite /U !total_scalar_cutoff_on.
  - by rewrite /U !total_scalar_cutoff_off // expr0n.
have hVSq : (fun x => V x ^+ 2) = total_scalar_cutoff S sqGrad.
  apply: funext=> x; case: (pselect (S x))=> hx.
  - by rewrite /V !total_scalar_cutoff_on.
  - by rewrite /V !total_scalar_cutoff_off // expr0n.
have hUZ (x : T) : ~ S x -> u x = 0.
  move=> hx.
  have hOutside : ~ (Kt `&` Kp) x by move=> [_ hp]; exact: hx (@hKS x hp).
  exact: hU0 x hOutside.
have hUB' (x : T) : NH (u x) <= L * U x.
  case: (pselect (S x))=> hx.
  - rewrite /U total_scalar_cutoff_on //; exact: hUB.
  - by rewrite /U total_scalar_cutoff_off // (hUZ x hx) inner_norm0 mulr0.
have hV0 (x : T) : 0 <= V x.
  case: (pselect (S x))=> hx.
  - rewrite /V total_scalar_cutoff_on //; exact: inner_norm_nonnegative.
  - by rewrite /V total_scalar_cutoff_off.
have hEE : err = (fun x => NH (u x) ^+ 2 + 2 * `|phi x| * NH (u x) * V x).
  apply: funext=> x; case: (pselect (S x))=> hx.
  - by rewrite /V total_scalar_cutoff_on.
  - by rewrite /err (hUZ x hx) inner_norm0 !mulr0 !mul0r.
rewrite -hUSq in ha; rewrite -hVSq in hs.
have hv' := hv.
rewrite hEE in hv'.
have hb := @elliptic_localization_error_from_squares R T mu hm phi
  (fun x => NH (u x)) U V eps q C a s delta P v hC hq he hP hCP hCPD
  (fun _ => inner_norm_nonnegative hH _) hV0 hAmp hUB' ha hs
  hv'.
exists w,z; split=> //; split=> //.
apply: le_trans _ hCoer.
have hUpper := ler_wpM2l (addr_ge0 (ltW hc) hM0) hb.
lra.
Qed.
End FrozenCutoffEstimate.
