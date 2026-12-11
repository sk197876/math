(** Giusti (2003), section 3.4, Theorem 3.12. Once the value and
    its weak first derivatives have continuous representatives,
    approximate both uniformly on a compact interior patch using
    the same mollification. The derivative of the mollification
    is the mollification of the corresponding weak partial. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample ScalarNormMetricCompleteness
  Hom NormDifferentialUP NormClassOneUP NormRegularity FiniteCoordinates
  MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarCutoff
  SmoothCompactSet SmoothingConvolutionUP SmoothingKernelSealed SmoothingDilationSealed
  SmoothingDilationSmooth SmoothingDilationNonzeroRadius CompactSmoothConvolutionSmoothness
  ContinuousCompactConvolution ContinuousSmoothingLocallyUniform.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation LocalMollification
  MollificationLocalSummability MollificationLpConvergence MollificationLpRestriction MollificationFirstPartial.
From Giusti2003 Require Import BoundaryMollificationWeakPartial SobolevLocalConvolutionAgreement.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevContinuousWeakApproximation.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation phi := (@SmoothingKernel.value R m).
Local Notation psi := (@SmoothingDilation.value R m phi).
Local Notation e := (@coordinate_basis R m).
Variables (U : set X) (p d : R) (K : smooth_compact_set GX setT).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)) (hp : 1 < p) (hd : 0 < d)
  (hK : smooth_compact_carrier K `<=` @gt_7_3_interior_domain R m U d).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation cut f := (@total_scalar_cutoff R T U f).
Local Notation C0 f := (norm_class_zero NX NS setT f).
Local Notation C1 f D := (is_norm_class_one_field NX NS setT f D).
Local Notation L f := (total_scalar_lp mu p%:E f).
Local Notation Weak i f w := (has_weak_derivative hU (gt_one_coordinate_multiindex i) f w).

Local Lemma giusti_3_12_continuous_global_mollification (u : X -> R^o) :
  C0 u -> exists g : R -> X -> R, forall h, 0 < h -> is_smoothing_convolution GS (psi h) u (g h).
Proof.
move=> hu.
have hChoice h : exists v : X -> R, 0 < h -> is_smoothing_convolution GS (psi h) u v.
  case: (pselect (0<h))=> hh; last by exists (fun _ => 0)=> hh'; exact: False_ind _ (hh hh').
  have hK0 := @SmoothingKernel.laws R m.
  have hD0 := @SmoothingDilation.laws R m phi.
  have [v hv] := @continuous_compact_convolution_exists R m R^o NS GS
    (@scalar_norm_metric_complete R) u hu (psi h) (@smoothing_dilation_smooth R m phi hK0 psi hD0 h hh)
    h (@smoothing_dilation_zero_beyond_radius R m phi psi hK0 hD0 h hh).
  by exists v.
have [g hg] := choice hChoice.
by exists g.
Qed.

Theorem giusti_3_12_continuous_weak_uniform_approximation (u : X -> R^o) (w : 'I_m -> X -> R^o) :
  C0 u -> L u -> (forall i, C0 (w i) /\ L (w i) /\ Weak i u (w i)) ->
  forall eps, 0 < eps -> exists (v : X -> R^o) (D : X -> Hom X R^o), C1 v D /\
    (forall x, smooth_compact_carrier K x -> `|v x-u x| < eps) /\
    (forall x i, smooth_compact_carrier K x -> `|D x (e i)-w i x| < eps).
Proof.
move=> hu0 hu hW eps he.
have hK0 := @SmoothingKernel.laws R m.
have hD0 := @SmoothingDilation.laws R m phi.
have hCut f : L f -> total_scalar_lp Leb p%:E (cut f).
  move=> hf.
  exact: (@gt_7_2_zero_extension_lp_isometry R T Leb hm p (ltW hp) U hUM f hf).1.
have huL := @hCut u hu.
have [v hv] := @gt_7_13_smoothing_family_lp R m phi psi hK0 hD0 p hp (cut u) huL.
have hWChoice i : exists g : R -> X -> R, forall h, 0 < h ->
    is_smoothing_convolution GS (psi h) (cut (w i)) (g h).
  have [g hg] := @gt_7_13_smoothing_family_lp R m phi psi hK0 hD0 p hp (cut (w i)) (@hCut (w i) (hW i).2.1).
  by exists g=> h hh; exact: (hg h hh).1.
have [z hz] := choice hWChoice.
have [v' hv'] := @giusti_3_12_continuous_global_mollification u hu0.
have [z' hz'] := choice (fun i => @giusti_3_12_continuous_global_mollification (w i) (hW i).1).
have hApprox f g : C0 f ->
    (forall h, 0 < h -> is_smoothing_convolution GS (psi h) f (g h)) ->
    exists delta, 0 < delta /\ forall h, 0 < h -> h < delta ->
      forall x, smooth_compact_carrier K x -> `|g h x-f x| < eps.
  move=> hC hG.
  exact (@continuous_smoothing_locally_uniform R m R^o NS GS (@scalar_norm_metric_complete R)
    phi hK0 psi hD0 f g hG hC K eps he).
have [delta0 [hd0 hVu]] := @hApprox u v' hu0 hv'.
have [delta hD] := choice (fun i => @hApprox (w i) (z' i) (hW i).1 (hz' i)).
have hMin (s : seq 'I_m) : exists r0, 0 < r0 /\ forall i, i \in s -> r0 <= delta i.
  elim: s=> [|i s [r0 [hr0 hs]]]; first by exists 1; split; [exact: ltr01|move=> j; rewrite in_nil].
  exists (Num.min (delta i) r0); split; first by rewrite lt_min (hD i).1 hr0.
  move=> j; rewrite in_cons=> /orP[/eqP ->|hj].
  - by rewrite ge_min lexx.
  by apply: le_trans (hs j hj); rewrite ge_min lexx orbT.
have [a [ha hA]] := hMin (enum 'I_m).
pose b := Num.min d (Num.min delta0 a).
pose h := b / 2.
have hb : 0 < b by rewrite /b !lt_min hd hd0 ha.
have hh : 0 < h by rewrite /h divr_gt0 ?ltr0n.
have hhB : h < b.
  rewrite /h ltr_pdivrMr ?ltr0n // -{1}[b]mulr1 (ltr_pM2l hb).
  by change (is_true ((1%:R : R) < 2%:R)); rewrite ltr_nat.
have hhD : h < d by apply: lt_le_trans hhB _; rewrite /b ge_min lexx.
have hh0 : h < delta0 by apply: lt_le_trans hhB _; rewrite /b !ge_min lexx !orbT.
have hhA : h < a by apply: lt_le_trans hhB _; rewrite /b !ge_min lexx !orbT.
have hLoc := @gt_7_2_finite_lp_locally_integrable R m p (cut u) hp huL.
have hKer := @smoothing_dilation_smooth R m phi hK0 psi hD0 h hh.
have hOff := @smoothing_dilation_zero_beyond_radius R m phi psi hK0 hD0 h hh.
have hV := @compact_smooth_convolution_smooth R m R^o NS GS
  (@scalar_norm_metric_complete R) (@scalar_norm_separable R) (cut u) hLoc (psi h) h (v h)
  hKer hOff (hv h hh).1.
have [D hDv] := (@norm_class_firstP R X R^o NX NS GX GS setT (v h)).1 (hV 1%N).
have hAK x : smooth_compact_carrier K x -> @gt_7_3_interior_domain R m U h x.
  move=> hx; have [t [ht hT]] := @hK x hx.
  by exists t; split=> //; exact: lt_trans hhD ht.
have hE f g g' x : smooth_compact_carrier K x ->
    is_smoothing_convolution GS (psi h) (cut f) g ->
    is_smoothing_convolution GS (psi h) f g' -> g x=g' x.
  move=> hx hg hg'.
  exact: (@giusti_3_12_local_convolution_agreement R m U (psi h) (cut f) f g g' h hOff
    (fun y hy => @total_scalar_cutoff_on R T U f y hy) x (hAK x hx) hg hg').
exists (v h),D; split=> //; split.
- move=> x hx.
  by rewrite (@hE u (v h) (v' h) x hx (hv h hh).1 (hv' h hh)); exact: hVu h hh hh0 x hx.
move=> x i hx.
have hPartial := @giusti_3_6_mollify_weak_partial R m U hU h 1%N (gt_one_coordinate_multiindex i)
  u (w i) (v h) (z i h) x hh (hAK x hx) (hW i).2.2 hLoc (hv h hh).1 (hz i h hh).
have eD := @gt_7_3_first_partial_differential R m setT (v h) i x (z i h x) (D x)
  (@norm_class_one_differential R X R^o NX NS setT (v h) D hDv x Logic.I) hPartial.
rewrite eD (@hE (w i) (z i h) (z' i h) x hx (hz i h hh) (hz' i h hh)).
have hle : a <= delta i by apply: hA; rewrite mem_enum.
exact: ((hD i).2 h hh (lt_le_trans hhA hle) x hx).
Qed.
End SobolevContinuousWeakApproximation.
