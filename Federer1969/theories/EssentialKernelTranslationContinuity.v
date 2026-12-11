(** Federer (1969), 5.2.7, p. 542: translations of the kernel
    tend to the kernel in L1 on every bounded ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormClassOneUP MetricClosedBalls
  CompactNearbyUniformContinuity EuclideanLebesgueDimensions EuclideanClosedBallGrowth
  EuclideanNormClosedBalls EuclideanDistributionMeasureContext TopologicalBorel
  SmoothCompactSet LocallyIntegrableVectorFieldUP EssentialKernelSmallBallIntegral
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureCharacteristicIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed PartialFunctionBasic
  MeasurableFunctionUP MeasurableGraphEquivalence
  EssentialKernelRealCutoffMeasurable MeasurableNormedFunctionUP MeasurableTotalNormedArithmetic
  SeparableTargetNormedMeasurability PushforwardMeasurabilityTransfer
  VectorDaniellHypotheses VectorDaniellPairingMeasurability TotalVectorNormIntegrability InvariantRealIntegral
  SummableRealFunctionUP SummableRealArithmetic ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [kernel_translation_error_budget]: Federer 5.2.7,
    p. 542, the translated norm integral tends to zero. The two small
    ball terms and the uniform bound on the annulus fit the error bound. *)
Local Lemma kernel_translation_error_budget (R:realType) (e a c v b:R) :
  0<c -> a<e/3 -> c*(3*(v+1))=e -> b<=a+a+c*v -> b<e.
Proof. move=>hc ha hC hB; nra. Qed.

Section KernelTranslations.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation T := (real_norm_metric_space hN).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation ball := (fun r=>@metric_closed_ball R T 0 r).
Local Notation punctured := (fun x:X=>is_true (x!=0)).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Variable K : X -> V.

(** Source for [kernel_translation_difference_measurable]: Federer
    5.2.7, p. 542, the integrand of the translated kernel difference.
    Substitution and the original measurable vector operations ensure
    that the norm of this difference is measurable. *)
Local Lemma kernel_translation_difference_measurable h r :
  is_separable_normed_space hNV ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  is_measure_measurable_function mu (real_total_integrand (fun w=>
    if pselect (ball r w) then NV (K (w+h)-K w) else 0)).
Proof.
move=>[S [hCount hDense]] hLocal.
pose E := real_norm_metric_space hNV.
have hK := locally_integrable_vector_measurable hLocal.
have hTrans : is_measure_measurable_function mu (partial_function_total (fun w:X=>(K (w+h):E))).
  have hf := @measurable_function_pushforward_precompose R X X E (fun w=>w+h) mu
    (partial_function_total (fun w=>(K w:E))) (addIr h).
  rewrite (@euclidean_distribution_measure_translation R m h) in hf.
  apply: (measurable_function_graph_equivalent _ (hf hK))=>w y; reflexivity.
have hNormed := @separable_target_measurable_normed R X V NV hNV S mu hm _ hCount hDense hK.
have hShift := @separable_target_measurable_normed R X V NV hNV S mu hm _ hCount hDense hTrans.
have hNeg := @measurable_normed_total_scale R X V NV hNV mu hm (-1) K hNormed.
have hDiff := @measurable_normed_total_add R X V NV hNV mu hm
  (fun w=>K (w+h)) (fun w=>(-1)*:K w) hShift hNeg.
have hEq : (fun w:X=>K (w+h)+(-1)*:K w)=(fun w:X=>K (w+h)-K w).
  by apply: funext=>w; rewrite scaleN1r.
rewrite hEq in hDiff.
have hNorm := @total_vector_norm_integrand_measurable R X V NV hNV mu hm _ hDiff.1.
have hBall := @euclidean_distribution_measure_borel R m (ball r)
  (closed_borel_set (@metric_closed_ball_closed R T 0 r)).
exact: (@kernel_real_cutoff_measurable R X mu hm (ball r)
  (fun w=>NV (K (w+h)-K w)) hBall hNorm).
Qed.

(** Source for [essential_kernel_translation_integral_exists]: Federer
    5.2.7, p. 542, the translated norm integral in the convolution
    estimate. The integral is finite for every translation. A
    larger compact ball contains the translated integration region. *)
Theorem essential_kernel_translation_integral_exists (r:R) (h:X) :
  is_separable_normed_space hNV ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  exists a:R, is_measure_integral mu (real_total_integrand (fun w=>
    if pselect (ball r w) then NV (K (w+h)-K w) else 0)) a%:E.
Proof.
move=>hSep hLocal.
pose s := r+N h.
pose C := @Build_smooth_compact_set R X N hN setT (ball r) (fun _ _=>Logic.I)
  (@euclidean_norm_closed_ball_compact R m 0 r).
pose D := @Build_smooth_compact_set R X N hN setT (ball s) (fun _ _=>Logic.I)
  (@euclidean_norm_closed_ball_compact R m 0 s).
have [a ha] := locally_integrable_vector_compact_norm hLocal C.
have [b hb] := locally_integrable_vector_compact_norm hLocal D.
pose F w := if pselect (ball r w) then NV (K (w+h)-K w) else 0.
pose G w := if pselect (ball r w) then NV (K w) else 0.
pose H w := if pselect (ball s w) then NV (K w) else 0.
have hShift := @invariant_real_total_integral R X mu hm (fun w=>w+h) H b
  (addIr h) (@euclidean_distribution_measure_translation R m h) hb.
have hInt := real_total_integral_add hm ha hShift.
have hWide w : ball r w -> ball s (w+h).
  rewrite (@euclidean_norm_closed_ballE R m 0 r) (@euclidean_norm_closed_ballE R m 0 s).
  change (is_true (N (w-0)<=r) -> is_true (N (w+h-0)<=s)).
  rewrite !subr0=>hw.
  exact: le_trans (real_seminorm_triangle hN.1 w h) (lerD hw (lexx (N h))).
have hBound w : `|F w|<=G w+H (w+h).
  rewrite /F /G /H.
  case: (pselect (ball r w))=>hw.
  - case: (pselect (ball s (w+h)))=>hz; last by exfalso; exact: hz (hWide w hw).
    rewrite (ger0_norm (real_seminorm_nonnegative hNV.1 _))
      [NV (K w)+NV (K (w+h))]addrC.
    have hTri := real_seminorm_triangle hNV.1 (K (w+h)) (-K w).
    by rewrite (real_seminorm_negate hNV.1) in hTri.
  - rewrite normr0 add0r; case: (pselect (ball s (w+h)))=>hz.
    + exact: real_seminorm_nonnegative hNV.1 _.
    + exact: lexx.
have hMeas := kernel_translation_difference_measurable h r hSep hLocal.
have [c [hc _]] := @real_total_dominated_integral R X mu hm F _ (a+b) hMeas hInt hBound.
by exists c.
Qed.

(** Source for [essential_kernel_translation_integral_small]: Federer
    5.2.7, p. 542, the translated difference integral tends to zero.
    On a small ball both terms have small integral. On the compact
    annulus away from the origin the kernel is uniformly continuous. *)
Theorem essential_kernel_translation_integral_small (r e : R) :
  (0<m)%N -> 0<r -> 0<e -> is_separable_normed_space hNV ->
  norm_class_zero N NV punctured K ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  exists delta:R, 0<delta /\ forall h:X, N h<delta ->
    exists a:R, is_measure_integral mu (real_total_integrand (fun w=>
      if pselect (ball r w) then NV (K (w+h)-K w) else 0)) a%:E /\ a<e.
Proof.
move=>hDim hr he hSep hContinuous hLocal.
have he3 : 0<e/3 by rewrite divr_gt0 // ltr0n.
have [d [hd hSmall]] := @essential_kernel_small_ball_norm_integral R m V NV hNV K
  (e/3) hDim he3 hLocal.
have [a [ha hAe]] := hSmall d hd (lexx d).
pose v := @euclidean_closed_unit_volume R m * r^+m.
have hv : 0<=v := mulr_ge0 (ltW (@euclidean_closed_unit_volume_laws R m).2) (exprn_ge0 _ (ltW hr)).
pose c := e/(3*(v+1)).
have hc : 0<c by rewrite /c divr_gt0 //; nra.
pose C : set T := ball r `&` ~` [set x:T|mdist (0:T) x<d/2].
have hClosedBall := @metric_closed_ball_closed R T 0 r.
have hClosed : @closed T (~` [set x:T|mdist (0:T) x<d/2]) :=
  open_closedC (@metric_open_ball_open R T 0 (d/2)).
have hCompact : @compact T C :=
  compact_closedI (@euclidean_norm_closed_ball_compact R m 0 r) hClosed.
have hNormDistance (w:T) : mdist (0:T) w=N w.
  by rewrite real_norm_metric_distanceE sub0r (real_seminorm_negate hN.1).
have hAway w : C w -> d/2<=N w.
  move=>[_ hw]; rewrite leNgt; apply/negP=>hwN; apply:hw.
  change (is_true (mdist (0:T) w<d/2)); by rewrite hNormDistance.
have hDomain w : C w -> punctured w.
  move=>hw; have hNw := hAway w hw.
  apply/eqP=>h0.
  rewrite h0 (real_seminorm_zero hN.1) in hNw.
  lra.
have [rho [hRho hUniform]] := @norm_class_zero_compact_uniform_nearby R X V N NV hN hNV
  punctured C K hCompact hDomain hContinuous c hc.
exists (Num.min rho (d/2)); split; first by rewrite lt_min hRho divr_gt0 // ltr0n.
move=>h; rewrite lt_min=>/andP [hHRho hHD].
pose F w := if pselect (ball r w) then NV (K (w+h)-K w) else 0.
pose G w := if pselect (ball d w) then NV (K w) else 0.
pose chi := @CharacteristicFunction.value R X (ball r).
have hChi := @CharacteristicFunction.laws R X (ball r).
have hBallMeas := @euclidean_distribution_measure_borel R m (ball r) (closed_borel_set hClosedBall).
have hIc := @measure_characteristic_integral R X mu hm (ball r) chi hChi hBallMeas.
rewrite (@euclidean_norm_closed_ball_measure R m 0 r hr) in hIc.
have hChiInt : is_measure_integral mu (real_total_integrand chi) v%:E.
  apply: (measure_integral_graph_equivalent _ hIc)=>w y; reflexivity.
have hChiScale := @real_total_integral_scale R X mu hm chi v c hChiInt.
have hGal := @invariant_real_total_integral R X mu hm (fun w=>w+h) G a
  (addIr h) (@euclidean_distribution_measure_translation R m h) ha.
pose H w := G w+G (w+h)+c*chi w.
have hInt := real_total_integral_add hm (real_total_integral_add hm ha hGal) hChiScale.
have hG0 w : 0<=G w.
  rewrite /G; case: (pselect (ball d w))=>hw.
  - exact: real_seminorm_nonnegative hNV.1 _.
  - exact: lexx.
have hF0 w : 0<=F w.
  rewrite /F; case: (pselect (ball r w))=>hw.
  - exact: real_seminorm_nonnegative hNV.1 _.
  - exact: lexx.
have hBound w : F w<=H w.
  rewrite /F /H.
  case:(pselect (ball r w))=>hw.
  - rewrite /chi (characteristic_on_set hChi hw) mulr1.
    case: (pselect (N w<d/2))=>hNear.
    * have hHalf : d/2+d/2=d by rewrite -mulr2n -[LHS]mulr_natr divfK ?pnatr_eq0.
      have hHalf0 : 0<=d/2 := divr_ge0 (ltW hd) (ler0n _ _).
      have hAdd : d/2<=d/2+d/2 by rewrite lerDl.
      have hdHalf : d/2<=d by rewrite hHalf in hAdd.
      have hNd := le_trans (ltW hNear) hdHalf.
      have hSum := real_seminorm_triangle hN.1 w h.
      have hNhd : N (w+h)<=d.
        apply: le_trans hSum _.
        by rewrite -hHalf; exact: lerD (ltW hNear) (ltW hHD).
      have hGNear (z:X) : N z<=d -> G z=NV (K z).
        move=>hz; have hzB : ball d z.
          change (is_true (mdist (0:T) z<=d)); by rewrite hNormDistance.
        rewrite /G; case: (pselect (ball d z))=>// hn; contradiction.
      rewrite (hGNear w hNd) (hGNear (w+h) hNhd).
      have hTri := real_seminorm_triangle hNV.1 (K (w+h)) (-K w).
      rewrite (real_seminorm_negate hNV.1) in hTri.
      rewrite [NV (K w)+NV (K (w+h))]addrC.
      apply: le_trans hTri _.
      by rewrite lerDl; exact: ltW hc.
    * have hwC : C w.
        split; first exact hw.
        change (~ is_true (mdist (0:T) w<d/2)); by rewrite hNormDistance.
      have hDiff : N ((w+h)-w)<rho.
        by rewrite [w+h]addrC addrK.
      have hPunctured : punctured (w+h).
        apply/eqP=>hZero.
        have hNw := hAway w hwC.
        have hShift : w = -h.
          have heq := congr1 (fun y:X=>y-h) hZero.
          change (w+h-h=0-h) in heq.
          by rewrite addrK sub0r in heq.
        by rewrite hShift (real_seminorm_negate hN.1) (lt_geF hHD) in hNw.
      have hD := hUniform w (w+h) hwC hPunctured hDiff.
      apply: le_trans (ltW hD) _.
      by rewrite lerDr; exact: addr_ge0 (hG0 w) (hG0 (w+h)).
  - rewrite /chi (characteristic_off_set hChi hw) mulr0 addr0.
    exact: addr_ge0 (hG0 w) (hG0 (w+h)).
have hMeas := kernel_translation_difference_measurable h r hSep hLocal.
have hAbs w : `|F w|<=H w by rewrite (ger0_norm (hF0 w)); exact: hBound.
have [b [hb hLeAbs]] := @real_total_dominated_integral R X mu hm F H _ hMeas hInt hAbs.
exists b; split; first exact hb.
have hLe := le_trans (ler_norm b) hLeAbs.
have hV1 : 0<v+1 by apply: lt_le_trans ltr01 _; rewrite lerDr.
have hThree : 0<(3:R) by rewrite ltr0n.
have hDen : 3*(v+1) != 0 := lt0r_neq0 (mulr_gt0 hThree hV1).
have hCeq : c*(3*(v+1))=e by rewrite /c divfK.
exact: (@kernel_translation_error_budget R e a c v b hc hAe hCeq hLe).
Qed.
End KernelTranslations.
