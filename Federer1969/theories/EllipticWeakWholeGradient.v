(** Federer (1969), 5.2.11, p. 550, first lines: if F : R^m -> R^(n-m)
    of class 1 satisfies
      int <DF(x) . D theta(x), Y> dL^m x = (Omega, D theta)
    for all theta in D(R^m, R^(n-m)), where Y is strongly elliptic with
    ellipticity bound c and Omega is continuous with compact support,
    and if |F(x)| <= C |x|^(1-m) whenever |x| >= r_0, then
      c |DF| <= |Omega|.
    Federer applies the basic estimate of 5.2.3 with rho = 2r,
      c |D F|_{0,r} <= |Omega| + c^(1/2) M^(1/2) r^(-1) |F|_{0,2r},
    and lets r approach oo. By 5.2.11, p. 550 (EllipticDecayBallNorm.v),
    |F|_{0,2r} <= L (2r)^(1/2), so r^(-1) |F|_{0,2r} approaches 0 for
    every m >= 1; Federer's remark |Omega * DE| < oo (m > 1) is not used.
    In 5.2.3 the bound M is replaced by sup{c, M}. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm InnerMetric
  InnerNormInequalities GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts HomSpaceNormTopology
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity NormClassZeroArithmetic NormOpenDomainLaws
  EuclideanNormClosedBalls EuclideanDistributionMeasureContext
  SmoothCompactSet CoveringFamilyUP MetricClosedBalls CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm MeasureUP MeasureBasic
  MeasureRestriction MeasureAlmostUP MeasurableFunctionUP
  MeasurableNormedFunctionUP CountablyMeasurableUP
  CountablyMeasurableFunctions MeasureLpMembershipUP MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic PartialFunctionUP
  PartialFunctionBasic PartialZeroExtension MeasurableZeroExtension
  TopologicalBorel EuclideanLebesgueDimensions RealPower
  ContinuousCompactFieldIntegral EllipticL2 EllipticRestrictedL2
  EllipticL2PairingBound EllipticPairingGraphs EllipticCompactPairingTransfer
  EllipticCompactL2Norm EllipticCompactTestNorm EllipticLocalMeasurability
  EllipticSystemForms EllipticWeakSystems EllipticCoefficientContinuity
  EllipticTestGradient EllipticWeakEstimate EllipticBallExhaustionNorm
  ClassOneWeakHarmonic BallL2Comparisons Federer5214Lemmas
  EllipticDecayBallNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticWeakWholeGradient.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation J := (@euclidean_inner_product R k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).
Local Notation Ft g := (partial_function_total (fun x : T => (g x : TY))).
Local Notation ball r := (@metric_closed_ball R NT 0 r).

Let restrict_whole : measure_restrict mu [set x : T | setT x] = mu.
Proof.
apply: funext=> A; rewrite /measure_restrict; congr (mu _).
by apply/seteqP; split=> x // [].
Qed.

Let test_support (th : X -> Y) : is_elliptic_system_test setT th ->
  exists C : smooth_compact_set GX setT,
    forall x, ~ smooth_compact_carrier C x -> th x = 0.
Proof.
move=> [_ [K [hK [_ hOff]]]].
have hKN := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact NT ((fun x : X => x) @` K)) in hKN.
rewrite image_id in hKN.
by exists (@Build_smooth_compact_set R X NX GX setT K (fun _ _ => Logic.I)
  hKN).
Qed.

Let ball_support (r : R) :
  exists C : smooth_compact_set GX setT,
    forall x, ~ smooth_compact_carrier C x -> r < NX x.
Proof.
have hKN : @compact NT [set x : NT | ball r x] :=
  @euclidean_norm_closed_ball_compact R m 0 r.
exists (@Build_smooth_compact_set R X NX GX setT (ball r)
  (fun _ _ => Logic.I) hKN)=> x /= hx.
rewrite ltNge; apply/negP=> hle; apply: hx.
by change (NX (0 - x) <= r); rewrite sub0r inner_normN.
Qed.

(** A continuous field with compact support is square summable on R^m. *)
Let compact_field_l2 (V : lmodType R) (B : V -> V -> R)
    (hB : is_inner_product B) (f : X -> V) (C : smooth_compact_set GX setT) :
  norm_class_zero NX (inner_norm hB) setT f ->
  (forall x, ~ smooth_compact_carrier C x -> f x = 0) ->
  is_measure_measurable_function mu
    (partial_function_total (fun x : T => (f x : inner_metric_space hB))) /\
  exists a : R, elliptic_l2_norm mu
    (partial_function_total (fun x : T => (f x : inner_metric_space hB))) =
    a%:E /\ 0 <= a.
Proof.
move=> hf hOff.
have [hM [a [ha [ha0 _]]]] := @elliptic_compact_test_l2_finite R m V B hB
  setT C f hf (fun x _ => hOff x).
by rewrite restrict_whole in hM ha; split=> //; exists a.
Qed.

(** The L^2 membership of a continuous field with compact support,
    Federer 5.2.3, p. 536, with 2.3.4, p. 76, and 2.4.12, p. 86. *)
Let compact_field_lp2 (V : lmodType R) (B : V -> V -> R)
    (hB : is_inner_product B) (f : X -> V) (C : smooth_compact_set GX setT) :
  norm_class_zero NX (inner_norm hB) setT f ->
  (forall x, ~ smooth_compact_carrier C x -> f x = 0) ->
  @is_measure_lp_function R T V (inner_norm hB) (inner_norm_real_norm hB)
    (measure_restrict mu [set x : T | setT x]) 2%R
    (partial_function_total (fun x : T => (f x : inner_metric_space hB))).
Proof.
move=> hf hOff.
have [_ [a [ha _]]] := compact_field_l2 hf hOff.
have hN := @continuous_euclidean_field_measurable_normed R m V (inner_norm hB)
  (inner_norm_real_norm hB) f hf.
rewrite restrict_whole.
split; first by rewrite ler1n.
split; first exact: hN.
split; first by move: ha; rewrite /elliptic_l2_norm=> ->; exact: ltry.
apply: (countably_measurable_function_on_countable_source hm).
- change (closed [set (0 : real_norm_metric_space (inner_norm_real_norm hB))]).
  apply: accessible_closed_set1; apply: hausdorff_accessible.
  exact: metric_hausdorff.
- exact: euclidean_lebesgue_countably_measurable.
- exact: hN.1.
Qed.

(** The pairing (f, theta) of a continuous map with a test. *)
Let test_pairing (f th : X -> Y) :
  norm_class_zero NX NY setT f -> is_elliptic_system_test setT th ->
  exists a : R, elliptic_l2_pairing mu J (Ft f) (Ft th) a%:E.
Proof.
move=> hf hT.
have [C hOff] := test_support hT.
pose L := smooth_compact_carrier C.
have hT0 : norm_class_zero NX NY setT th.
  exact: (norm_class_zeroP GX GY setT th).1 (hT.1 0%N).
have hLClosed := compact_closed (@metric_hausdorff R NT)
  (smooth_compact_is_compact C).
have hLMeas := @euclidean_distribution_measure_borel R m L
  (closed_borel_set hLClosed).
have hFM := elliptic_whole_l2_from_class_zero hf.
have [lF hlF] := @elliptic_continuous_field_compact_l2_finite R m Y J hY
  setT L L f (smooth_compact_is_compact C) (fun _ _ => Logic.I)
  (fun _ h => h) hf.
pose F0 := @partial_function_zero_extension T TY 0 L (Ft f).
have hFM0 := @measurable_zero_extension R T TY mu hm 0 L (Ft f) hLMeas hFM.
have hLF := @elliptic_l2_norm_zero_extension R T Y J hY mu hm L (Ft f)
  hLMeas hFM.
rewrite hlF in hLF.
have [hTM [p0 [hTP _]]] := compact_field_l2 hT0 hOff.
have [a0 [ha0 _]] := @elliptic_l2_pairing_bound R T Y J hY k
  (@coordinate_basis R k) (@coordinate_basisP R k) mu hm F0 (Ft th) lF p0
  hFM0 hTM hLF hTP.
exists a0.
have hSupp : measure_almost_everywhere mu [set x | L x \/ th x = 0].
  rewrite /measure_almost_everywhere.
  have -> : ~` [set x | L x \/ th x = 0] = set0.
    apply/seteqP; split=> x // hx; apply: hx.
    by case: (pselect (L x))=> hL; [left|right; exact: hOff].
  exact: (measure_empty hm).
exact: (@elliptic_pairing_with_compact_test R T Y J hY mu hm L f th a0
  hSupp).2 ha0.
Qed.

Section WholeBound.
Variables (Up : S_m H R^o 2) (c M C r0 : R) (F : X -> Y) (Om : X -> H).
Hypotheses (hm0 : (0 < m)%N) (hEll : is_strong_ellipticity_bound Up c)
  (hUp : (symmetric_operator_norm GH.1 NS Up <= M%:E)%E)
  (hF : norm_class GX GY setT F 1%N) (hOm : norm_class_zero NX NH setT Om)
  (hSupp : exists r : R, forall x, r < NX x -> Om x = 0)
  (hDecay : forall x, r0 <= NX x ->
    NY (F x) <= C * real_power (NX x) (1 - m%:R))
  (hWeak : forall theta : X -> Y, is_elliptic_system_test setT theta ->
    exists a : R,
      is_elliptic_energy setT (fun _ => Up) (D setT F) (D setT theta) a /\
      elliptic_l2_pairing mu Q (Ht Om) (Ht (D setT theta)) a%:E).

Let M' := Num.max c M.
Let chi0 := Ft (fun _ : X => (0 : Y)).

Let hc : 0 < c.
Proof. exact: hEll.1. Qed.

Let hcM : c <= M'.
Proof. by rewrite le_max lexx. Qed.

Let hBound : forall x : X, setT x ->
  (symmetric_operator_norm GH.1 NS ((fun _ => Up) x) <= M'%:E)%E.
Proof.
move=> x _; apply: le_trans hUp _.
by rewrite lee_fin le_max lexx orbT.
Qed.

Let hCoef : is_elliptic_coefficient_continuous NX GH setT (fun _ => Up).
Proof.
move=> x _ e he; exists 1; split=> // y _ _.
apply: le_lt_trans (_ : _ <= 0%:E)%E _; last by rewrite lte_fin.
apply/symmetric_operator_norm_bound=> t _.
by rewrite subrr sform_zeroE normr0.
Qed.

Let hShift : is_elliptic_shifted_coercivity setT (fun _ => Up) 0 c.
Proof.
move=> th hT.
have [b [s [hb [hs hcs]]]] := hEll.2 th hT.
have hT0 : norm_class_zero NX NY setT th.
  exact: (norm_class_zeroP GX GY setT th).1 (hT.1 0%N).
have [a ha] := test_pairing hT0 hT.
exists b, a, s; split; first exact: hb.
split; first by rewrite restrict_whole.
by split; [exact: hs|rewrite mul0r addr0].
Qed.

Let hOmC : exists Cs : smooth_compact_set GX setT,
  forall x, ~ smooth_compact_carrier Cs x -> Om x = 0.
Proof.
have [r hr] := hSupp.
have [Cs hCs] := ball_support r.
by exists Cs=> x hx; apply: hr; exact: hCs.
Qed.

Let hSol : is_elliptic_weak_solution setT (fun _ => Up) 0 (Ht Om) chi0 F.
Proof.
have [Cs hCs] := hOmC.
split; first exact: hF.
split; first exact: compact_field_lp2 hOm hCs.
split.
  have [Cz hCz] := ball_support 0.
  apply: (compact_field_lp2 (f := fun _ : X => (0 : Y)) (C := Cz)) => //.
  exact: (@norm_class_zero_constant R X Y NX NY GY setT 0
    (fun x _ => norm_full_domain_interior NX x)).
move=> th hT.
have [a [hE hP]] := hWeak hT.
have hF0 := norm_class_continuous hF.
have [a1 ha1] := test_pairing hF0 hT.
have ha1' := (elliptic_total_pairing_integral_iff J mu F th a1%:E).1 ha1.
have hz := real_total_integral_scale hm 0 ha1'.
exists a, a1, a, 0; split; first exact: hE.
split; first by rewrite restrict_whole.
split; first by rewrite restrict_whole.
split; last by rewrite mul0r !addr0.
rewrite restrict_whole; apply/elliptic_total_pairing_integral_iff.
rewrite mul0r in hz.
suff -> : (fun x => J ((fun _ : X => (0 : Y)) x) (th x)) =
  (fun x => 0 * J (F x) (th x)) by [].
by apply: funext=> x; rewrite mul0r (bil0l (inner_bilinear hY)).
Qed.

Let hDF : norm_class_zero NX NH setT (D setT F).
Proof. exact: elliptic_gradient_hilbert_continuous hF. Qed.

Let hDFM : is_measure_measurable_function mu (Ht (D setT F)).
Proof. exact: elliptic_whole_l2_from_class_zero hDF. Qed.

Let chi_ball (rho : R) : 0 < rho ->
  elliptic_ball_l2_norm (0%R : T) rho chi0 = 0%:E.
Proof.
move=> hrho.
have h0 : norm_class_zero NX NY setT (fun _ : X => (0 : Y)) :=
  @norm_class_zero_constant R X Y NX NY GY setT 0
    (fun x _ => norm_full_domain_interior NX x).
have hM := elliptic_ball_l2_from_class_zero (W := setT) (b := (0%R : T))
  (r := rho) (fun _ _ => Logic.I) h0.
apply/eqP; rewrite eq_le; apply/andP; split; last first.
  exact: elliptic_l2_norm_nonnegative (measure_restrict_is_measure hm _) hM.
have hB0 : forall x : T, metric_open_ball (0%R : T) rho x ->
    NY ((fun _ : X => (0 : Y)) x) <= 0.
  by move=> x _; rewrite inner_norm0.
have := elliptic_ball_l2_constant_bound hrho (lexx 0) hM hB0.
by rewrite mul0r.
Qed.

(** The tail term of the basic estimate tends to 0: for A >= 0 and
    e > 0, A (2r)^(1/2) / r <= e whenever r >= 2 A^2 / e^2 + 1. *)
Let tail_small (A e : R) : 0 <= A -> 0 < e ->
  exists R0 : R, 0 < R0 /\
    forall r, R0 <= r -> A * Num.sqrt (2 * r) / r <= e.
Proof.
move=> hA he.
pose R0 := 2 * A ^+ 2 / e ^+ 2 + 1.
have hR0 : 0 < R0.
  rewrite /R0; apply: ltr_pwDr ltr01 _.
  by rewrite divr_ge0 ?sqr_ge0 // mulr_ge0 ?sqr_ge0.
exists R0; split=> // r hr.
have hr0 : 0 < r := lt_le_trans hR0 hr.
have hr' : 2 * A ^+ 2 <= e ^+ 2 * r.
  apply: le_trans (_ : e ^+ 2 * R0 <= _); last first.
    by apply: ler_wpM2l; [exact: sqr_ge0|exact: hr].
  rewrite /R0 mulrDr mulr1 [e ^+ 2 * _]mulrC divfK; last first.
    by rewrite sqrf_eq0 gt_eqF.
  by rewrite lerDl sqr_ge0.
rewrite ler_pdivrMr //.
have -> : A * Num.sqrt (2 * r) = Num.sqrt (A ^+ 2 * (2 * r)).
  by rewrite [RHS]sqrtrM ?sqr_ge0 // sqrtr_sqr ger0_norm.
have -> : e * r = Num.sqrt ((e * r) ^+ 2).
  by rewrite sqrtr_sqr ger0_norm // mulr_ge0 // ltW.
rewrite ler_sqrt; last exact: sqr_ge0.
have -> : A ^+ 2 * (2 * r) = (2 * A ^+ 2) * r by ring.
have -> : (e * r) ^+ 2 = (e ^+ 2 * r) * r by ring.
by rewrite ler_pM2r.
Qed.

(** Source for [elliptic_weak_whole_gradient_core]: Federer 5.2.11,
    p. 550, first lines, under the standing hypotheses of this
    section. *)
Lemma elliptic_weak_whole_gradient_core :
  (c%:E * elliptic_l2_norm mu (Ht (D setT F)) <=
    elliptic_l2_norm mu (Ht Om))%E.
Proof.
have [Cs hCs] := hOmC.
have [_ [w [hw hw0]]] := compact_field_l2 hOm hCs.
have hOmW := elliptic_whole_l2_from_class_zero hOm.
have hwle : (elliptic_l2_norm mu (Ht Om) <= w%:E)%E by rewrite hw.
have hF0 := norm_class_continuous hF.
have [L [hL0 hL]] := elliptic_decay_ball_l2_bound hm0 hF0 hDecay.
pose A0 := Num.sqrt c * Num.sqrt M' * L.
have hA0 : 0 <= A0 by rewrite /A0 !mulr_ge0 ?sqrtr_ge0.
have hEst : forall r, 0 < r -> exists g : R,
    elliptic_ball_l2_norm (0%R : T) r (Ht (D setT F)) = g%:E /\
    c * g <= w + A0 * Num.sqrt (2 * r) / r.
  move=> r hr.
  have h2r : 0 < 2 * r by rewrite mulr_gt0.
  have hr2 : r < 2 * r by lra.
  have hBR : metric_open_ball (0%R : T) (2 * r) `<=` [set x : T | setT x].
    by [].
  have hG := (elliptic_weak_solution_ball_estimate openT (ltW hc) hcM hBound
    hCoef hSol hShift hr hr2 hBR).1.
  have hGM := elliptic_ball_l2_from_class_zero (W := setT) (b := (0%R : T))
    (r := r) (fun _ _ => Logic.I) hDF.
  have hG0 := elliptic_l2_norm_nonnegative (measure_restrict_is_measure hm _)
    hGM.
  have hFM := elliptic_ball_l2_from_class_zero (W := setT) (b := (0%R : T))
    (r := 2 * r) (fun _ _ => Logic.I) hF0.
  have [p [hp [_ hpL]]] := elliptic_ball_l2_finite hFM (hL _ h2r).
  have hOM := elliptic_ball_l2_from_class_zero (W := setT) (b := (0%R : T))
    (r := 2 * r) (fun _ _ => Logic.I) hOm.
  have [om [hom [_ homw]]] :=
    elliptic_ball_l2_finite hOM
      (elliptic_ball_le_whole (0%R : T) (2 * r) hOmW hwle).
  move: hG hG0; rewrite /elliptic_ball_l2_norm.
  case hg : (elliptic_l2_norm _ _)=> [g| |]; last 2 first.
  - by rewrite ltxx.
  - by move=> _; rewrite leeNy_eq.
  move=> _ _; exists g; split=> //.
  have := elliptic_weak_solution_finite_ball_estimate openT (ltW hc) hcM
    hBound hCoef hSol hShift hr hr2 hBR hg hp hom (chi_ball h2r).
  have -> : 2 * r - r = r by ring.
  rewrite mulr0 addr0=> hcg; apply: le_trans hcg _.
  apply: lerD homw _.
  apply: ler_wpM2r; first by rewrite invr_ge0 ltW.
  rewrite /A0 -[X in _ <= X]mulrA; apply: ler_wpM2l.
    by rewrite mulr_ge0 ?sqrtr_ge0.
  exact: hpL.
have hGw : forall e, 0 < e ->
    (elliptic_l2_norm mu (Ht (D setT F)) <= ((w + e) / c)%:E)%E.
  move=> e he.
  have [R0 [hR0 hR0e]] := tail_small hA0 he.
  rewrite -restrict_whole.
  apply: (@elliptic_increasing_domain_l2_bound R T H Q hH mu hm
    [set x : T | setT x] (fun n => metric_open_ball (0%R : T) (n%:R + R0))
    (fun x : T => (D setT F x : TH)) ((w + e) / c)).
  - by move=> n; exact: elliptic_open_ball_measurable.
  - by [].
  - move=> x _; exists (Num.bound (NX x))=> i hi.
    have hx := archi_boundP (inner_norm_nonnegative hX x).
    change (NX (0 - x) < i%:R + R0); rewrite sub0r inner_normN.
    apply: lt_le_trans hx _; apply: le_trans (_ : i%:R <= _).
      by rewrite ler_nat.
    by rewrite lerDl ltW.
  - by rewrite restrict_whole.
  - move=> n.
    have hn : 0 < n%:R + R0 by rewrite ltr_wpDl.
    have [g [hg hcg]] := hEst _ hn.
    change (elliptic_ball_l2_norm (0%R : T) (n%:R + R0) (Ht (D setT F)) <=
      ((w + e) / c)%:E)%E.
    rewrite hg lee_fin ler_pdivlMr // mulrC.
    apply: le_trans hcg _; rewrite lerD2l; apply: hR0e.
    by rewrite lerDr.
have hG0 := elliptic_l2_norm_nonnegative hm hDFM.
case hG : (elliptic_l2_norm mu (Ht (D setT F))) hG0 (hGw 1 ltr01)=> [g| |];
  last 2 first.
- by move=> _; rewrite leye_eq.
- by rewrite leeNy_eq.
move=> _ _; rewrite hw -EFinM lee_fin.
apply/ler_addgt0Pr=> e he.
by move: (hGw e he); rewrite hG lee_fin ler_pdivlMr // mulrC.
Qed.
End WholeBound.

(** Source for [elliptic_weak_whole_gradient_bound]: Federer 5.2.11,
    p. 550, first lines: c |DF| <= |Omega|, by the basic estimate of
    5.2.3 with rho = 2r and r approaching oo. *)
Lemma elliptic_weak_whole_gradient_bound (Up : S_m H R^o 2) (c M C r0 : R)
    (F : X -> Y) (Om : X -> H) :
  (0 < m)%N -> is_strong_ellipticity_bound Up c ->
  (symmetric_operator_norm GH.1 NS Up <= M%:E)%E ->
  norm_class GX GY setT F 1%N ->
  norm_class_zero NX NH setT Om ->
  (exists r : R, forall x, r < NX x -> Om x = 0) ->
  0 <= r0 ->
  (forall x, r0 <= NX x -> NY (F x) <= C * real_power (NX x) (1 - m%:R)) ->
  (forall theta : X -> Y, is_elliptic_system_test setT theta ->
     exists a : R,
       is_elliptic_energy setT (fun _ => Up) (D setT F) (D setT theta) a /\
       elliptic_l2_pairing mu Q (Ht Om) (Ht (D setT theta)) a%:E) ->
  (c%:E * elliptic_l2_norm mu (Ht (D setT F)) <=
    elliptic_l2_norm mu (Ht Om))%E.
Proof.
move=> hm0 hEll hUp hF hOm hSupp _ hDecay hWeak.
exact: (elliptic_weak_whole_gradient_core hm0 hEll hUp hF hOm hSupp hDecay
  hWeak).
Qed.
End EllipticWeakWholeGradient.
