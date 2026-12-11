(** Giusti (2003), section 3.3, pp. 88–89, preceding Theorem 3.6.
    On a smaller upper half-ball, translate the regularisation of
    the zero extension by twice its radius in the inward normal
    direction. The separation of the two radii keeps the smoothing
    kernel inside the round part of the larger ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal lra topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric FiniteCoordinates SphereIntegralParametric FiniteNormEquivalence
  EuclideanLebesgueDimensions Hom NormDifferentialUP NormClassOneUP NormRegularity NormClassHigherUP
  NormClassOneCompactLipschitz NormCompactFunctionBound LipschitzUP
  CompactSmoothConvolutionSmoothness ScalarNormMetricCompleteness LocalUniquenessExample
  SmoothingConvolutionUP SmoothingKernelSealed SmoothingDilationSealed SmoothingDilationSmooth SmoothingDilationNonzeroRadius
  MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarLpLattice TotalScalarLpClosure TotalScalarLpFiniteSeminorm TotalScalarCutoff.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  MollificationLpRestriction MollificationLocalSummability MollificationLpConvergence LocalMollification.
From Giusti2003 Require Import BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryReflectionLipschitzWeak BoundaryInwardHalfBallMargin
  BoundaryTranslatedMollificationError BoundaryMollificationWeakPartial
  BoundaryTranslatedClassicalDerivative BoundaryMollificationRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryInwardApproximation.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation e := (@coordinate_basis R m ord0).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation phi := (@SmoothingKernel.value R m).
Local Notation psi := (@SmoothingDilation.value R m phi).
Local Notation hm V := (measure_restrict_is_measure hLeb V).
Local Notation U r := [set x : T | NX x < r /\ 0 < x ord0].
Local Notation C r := [set x : T | NX x < r /\ 0 <= x ord0].
Local Notation mu W := (measure_restrict Leb W).
Variables s r p : R.
Hypotheses (hs : 0 < s) (hsr : s < r) (hp : 1 < p).
Local Notation cut f := (@total_scalar_cutoff R T (U r) f).
Local Notation hOpen t ht := (@giusti_3_4_open_upper_interior R n t ht).
Local Notation L gamma f := (total_scalar_lp gamma p%:E f).
Local Notation N gamma f := (finite_total_scalar_lp_norm gamma p%:E f).
Local Notation Weak t ht i f w := (has_weak_derivative (hOpen t ht) (gt_one_coordinate_multiindex i) f w).
Local Notation err f g := (fun x : X => f x-g x).
Local Notation shifted z f := (fun x : X => f (z+x)).

Local Lemma giusti_3_6_upper_half_ball_mass t : 0 < t ->
  measure_measurable Leb (U t) /\ exists a : R, 0 <= a /\ (mu (U t)) setT=a%:E.
Proof.
move=> ht.
have eU : [set x : T | 0 < @coordinate_head R n x] `&` [set x : T | NX x < t] = U t.
  by apply/seteqP; split=> x [h1 h2]; split.
by rewrite -eU; exact: (@giusti_10_3_round_half_patch_measure R n t ht).2.
Qed.

Theorem giusti_3_6_inward_lipschitz_weak_approximation
    (i : 'I_m) (u w : X -> R) :
  L (mu (U r)) u -> L (mu (U r)) w -> Weak r (lt_trans hs hsr) i u w ->
  forall eps, 0 < eps -> exists v z : X -> R,
    L (mu (U s)) v /\ L (mu (U s)) z /\ Weak s hs i v z /\
    N (mu (U s)) (err v u) < eps /\ N (mu (U s)) (err z w) < eps /\
    exists b c : R, 0 <= b /\ 0 <= c /\
      (forall x, C s x -> `|v x| <= b) /\
      (forall x y, C s x -> C s y -> `|v x-v y| <= c*NX (x-y)).
Proof.
move=> hu hw hWeak eps he.
have hr := lt_trans hs hsr.
have [hUM _] := @giusti_3_6_upper_half_ball_mass r hr.
have [hSM [b [hb hMass]]] := @giusti_3_6_upper_half_ball_mass s hs.
have hSub : U s `<=` U r by move=> x [hx hN]; split=> //; exact: lt_trans hx hsr.
have hCutL f : L (mu (U r)) f -> L Leb (cut f).
  move=> hf.
  exact: (@gt_7_2_zero_extension_lp_isometry R T Leb hLeb p (ltW hp) (U r) hUM f hf).1.
have hUL := @hCutL u hu.
have hWL := @hCutL w hw.
have hRestrict f g : L Leb f -> (forall x, U s x -> f x=g x) ->
    L (mu (U s)) g /\ N (mu (U s)) g <= N Leb f :=
  @giusti_3_6_mollification_restriction_bound R T Leb hLeb p (ltW hp) (U s) hSM f g.
have hU0 := (@hRestrict (cut u) u hUL (fun x hx => @total_scalar_cutoff_on R T (U r) u x (hSub x hx))).1.
have hW0 := (@hRestrict (cut w) w hWL (fun x hx => @total_scalar_cutoff_on R T (U r) w x (hSub x hx))).1.
have hPhi := @SmoothingKernel.laws R m.
have hPsi := @SmoothingDilation.laws R m phi.
have [f hF] := @gt_7_13_smoothing_family_lp R m phi psi hPhi hPsi p hp (cut u) hUL.
have [g hG] := @gt_7_13_smoothing_family_lp R m phi psi hPhi hPsi p hp (cut w) hWL.
have [d1 [hd1 hD1]] := @giusti_3_6_translated_mollification_lp R m phi psi hPhi hPsi p hp
  (cut u) f hUL (fun h hh => (hF h hh).1) eps he.
have [d2 [hd2 hD2]] := @giusti_3_6_translated_mollification_lp R m phi psi hPhi hPsi p hp
  (cut w) g hWL (fun h hh => (hG h hh).1) eps he.
pose d := Num.min (Num.min d1 d2) (r-s).
pose h := d/8.
have hd : 0 < d by rewrite /d !lt_min hd1 hd2 subr_gt0.
have hh : 0 < h by rewrite /h divr_gt0 ?ltr0n.
have h4 : 4*h < d.
  rewrite /h mulrA ltr_pdivrMr ?ltr0n //.
  rewrite [d*8]mulrC (ltr_pM2r hd).
  by change (is_true ((4%:R : R) < 8%:R)); rewrite ltr_nat.
have hh2 : 2*h < d.
  apply: lt_trans h4.
  rewrite (ltr_pM2r hh).
  by change (is_true ((2%:R : R) < 4%:R)); rewrite ltr_nat.
have hh1 : h < d.
  apply: lt_trans hh2.
  rewrite -{1}[h]mul1r (ltr_pM2r hh).
  by change (is_true ((1%:R : R) < 2%:R)); rewrite ltr_nat.
have h1 : d <= d1.
  by rewrite /d !ge_min lexx.
have h2 : d <= d2.
  by rewrite /d !ge_min lexx !orbT.
have hMargin : s+4*h < r.
  have hdR : d <= r-s by rewrite /d ge_min lexx orbT.
  have hSmall := lt_le_trans h4 hdR.
  rewrite ltrBrDl in hSmall.
  first [exact: hSmall | by move: hSmall; rewrite addrC].
pose shift := (2*h)*:e.
have hNorm : NX shift = 2*h.
  have h2h : 0 <= 2*h by rewrite mulr_ge0 ?ler0n ?ltW.
  by rewrite /shift inner_normZ coordinate_basis_inner_norm mulr1 (ger0_norm h2h).
pose v := shifted shift (f h).
pose z := shifted shift (g h).
have [hv0 hvB] := @hD1 h shift hh (lt_le_trans hh1 h1) ltac:(by rewrite hNorm; exact: lt_le_trans hh2 h1).
have [hz0 hzB] := @hD2 h shift hh (lt_le_trans hh1 h2) ltac:(by rewrite hNorm; exact: lt_le_trans hh2 h2).
have [hv1 hvBound] := @hRestrict (err v (cut u)) (err v u) hv0
  ltac:(move=> x hx; change (v x-cut u x=v x-u x);
    by rewrite (@total_scalar_cutoff_on R T (U r) u x (hSub x hx))).
have [hz1 hzBound] := @hRestrict (err z (cut w)) (err z w) hz0
  ltac:(move=> x hx; change (z x-cut w x=z x-w x);
    by rewrite (@total_scalar_cutoff_on R T (U r) w x (hSub x hx))).
have hAdd a a0 : L (mu (U s)) (err a a0) -> L (mu (U s)) a0 -> L (mu (U s)) a.
  move=> ha ha0.
  have hSum := @total_scalar_lp_add R T (mu (U s)) (hm (U s)) p%:E _ _ ha ha0.
  have eq : (fun x => a x-a0 x+a0 x) = a by apply: funext=> x; rewrite subrK.
  by rewrite eq in hSum.
have hv := @hAdd v u hv1 hU0.
have hz := @hAdd z w hz1 hW0.
have hLoc := @gt_7_2_finite_lp_locally_integrable R m p (cut u) hp hUL.
have hKernel := @smoothing_dilation_smooth R m phi hPhi psi hPsi h hh.
have hOff := @smoothing_dilation_zero_beyond_radius R m phi psi hPhi hPsi h hh.
have hF1 := @compact_smooth_convolution_smooth R m R^o NS GS
  (@scalar_norm_metric_complete R) (@scalar_norm_separable R) (cut u) hLoc
  (psi h) h (f h) hKernel hOff (hF h hh).1.
have hShift x : C s x -> @gt_7_3_interior_domain R m (U r) h (shift+x).
  move=> [hx hx0].
  exact: (@giusti_3_6_inward_half_ball_margin R n s r h x hh hMargin (conj (ltW hx) hx0)).
have hWV : Weak s hs i v z.
  apply: (@giusti_3_6_translated_classical_partial R m (U s) (hOpen s hs) p b hp hb hMass
    (f h) (g h) shift i hF1 hv hz)=> x [hx hx0].
  have hPartial := @giusti_3_6_mollify_weak_partial R m (U r) (hOpen r (lt_trans hs hsr)) h 1%N
    (gt_one_coordinate_multiindex i) u w (f h) (g h) (shift+x)
    hh (hShift x (conj hx (ltW hx0))) hWeak hLoc (hF h hh).1 (hG h hh).1.
  exact hPartial.
exists v,z; split=> //; split=> //; split=> //; split; first exact: le_lt_trans hvBound hvB.
split; first exact: le_lt_trans hzBound hzB.
have [D hD] := (@norm_class_firstP R X R^o NX NS GX GS setT (f h)).1 (hF1 1%N).
have hV1 := @giusti_3_6_translate_class_one R m (f h) D shift hD.
pose K := [set x : XT | NX (x-(0:X)) <= s].
have hK : compact K := @finite_norm_closed_ball_compact R X m (@coordinate_basis R m)
  (@coordinate_basisP R m) NX GX 0 s.
have hInK (x : X) : NX x < s -> K x.
  move=> hx; change (is_true (NX (x-(0:X)) <= s)).
  by rewrite subr0; exact: ltW hx.
have [a [ha hA0]] := @norm_class_zero_compact_bounded R X R^o NX NS GX GS setT K v hK
  (fun _ _ => Logic.I) (norm_class_one_zero hV1).
have [c [hc hC]] := @norm_class_one_compact_lipschitz R X R^o NX NS GX GS setT K v
  (ex_intro _ _ hV1) (fun _ _ => Logic.I) hK.
exists a,c; split; first exact: ltW ha.
split; first exact: ltW hc.
split.
- by move=> x [hx _]; exact: hA0 x (hInK x hx).
move=> x y [hx _] [hy _].
have hB := (hC.2 x y (hInK x hx) (hInK y hy)).
by rewrite !real_norm_metric_distanceE in hB.
Qed.
End BoundaryInwardApproximation.
