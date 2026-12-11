(** Giusti (2003), section 3.3, p. 89, preceding Theorem 3.6.
    Inward translations of the zero-extended fields tend to the
    original fields in Lp. Use compact continuous approximants
    from Gilbarg–Trudinger Lemma 7.2 for the density argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  EuclideanLebesgueDimensions EuclideanCompactLebesgueData EuclideanLebesgueCompactInner EuclideanRadonNormPresentation
  MeasureUP MeasureBasic SmoothCompactSet SmoothCompactInteriorThickening
  CompactSupportFunctionUP CompactFunctionUniformContinuity TotalScalarLpUP
  TotalScalarLpLattice TotalScalarLpClosure TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP RealPower.
From GT2001 Require Import MollificationLpTranslation MollificationUniformLp MollificationContinuousDensity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryInwardTranslationContinuity.
Variables (R : realType) (n : nat) (p : R).
Hypothesis hp : 1 <= p.
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation E := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation L := (total_scalar_lp Leb p%:E).
Local Notation N := (finite_total_scalar_lp_norm Leb p%:E).
Local Notation tau z f := (fun x : X => f (z+x)).
Local Notation diff f g := (fun x : X => f x-g x).
Local Notation K := (@compactly_supported_continuous_functions R E).
Local Notation support := (@real_function_support R E).
Local Notation shift f z := (@gt_7_25_scalar_lp_translation R n p f z).
Local Notation sub f g := (@total_scalar_lp_subtract R T Leb hm p%:E f g).
Local Notation hNorm := (@finite_total_scalar_lp_norm_laws R T Leb hm p%:E).

Lemma giusti_3_6_translate_compact_in_lp (f : E -> R) : K f -> L f ->
  forall eps, 0 < eps -> exists d, 0 < d /\ forall z, NX z < d ->
    N (diff (tau z f) f) < eps.
Proof.
move=> hK hf eps he.
pose C := support f.
pose A := @Build_smooth_compact_set R X NX GX setT C (fun _ _ => Logic.I) hK.2.
have [r [hr [D [hCover hThick]]]] := @smooth_compact_interior_thickening
  R X NX GX n (@coordinate_basis R n) (@coordinate_basisP R n) setT
  (fun x _ => norm_full_domain_interior NX x) A.
pose S := (smooth_compact_carrier D : set T).
pose mass := fine (Leb S).
have hM0 : 0 <= mass := fine_ge0 (measure_nonnegative hm S).
have hSM := @euclidean_smooth_compact_lebesgue_measurable R n setT D.
have hSF : Leb S \is a fin_num.
  rewrite ge0_fin_numE; last exact: measure_nonnegative hm S.
  exact: (@euclidean_smooth_compact_lebesgue_finite R n setT D).
have hMass : Leb S = mass%:E by rewrite /mass fineK.
pose B := real_power mass p^-1.
have hB : 0 <= B := real_power_nonnegative _ _.
pose e := eps/(B+1).
have hB1 : 0 < B+1 := ltr_wpDl hB ltr01.
have he0 : 0 < e by rewrite /e divr_gt0.
have [d [hd hUniform]] := @compact_function_uniform_translation R X NX GX f hK e he0.
exists (Num.min r d); split; first by rewrite lt_min hr hd.
move=> z; rewrite lt_min=> /andP[hzr hzd].
have hDiff := sub _ _ (shift f z hf).1 hf.
have hOff x : ~ S x -> (diff (tau z f) f) x=0.
  move=> hx.
  have hCx : ~ C x by move=> h; exact: hx (hCover x h).
  have hCz : ~ C (z+x).
    move=> h; apply: hx; apply: (hThick x (z+x) h).
    by rewrite [z+x]addrC opprD addrA subrr add0r inner_normN; exact: ltW hzr.
  by rewrite (real_function_zero_off_support hCx) (real_function_zero_off_support hCz) subrr.
have hBound x : `|f (z+x)-f x| <= e.
  by rewrite [z+x]addrC; exact: ltW (hUniform z hzd x).
have [_ hBnd] := @gt_7_1_finite_support_norm_bound R T Leb hm p
  _ S mass e hp hM0 (ltW he0) hSM hMass hDiff.2.1 (fun x _ => hBound x) hOff.
apply: le_lt_trans hBnd _.
rewrite /e mulrAC ltr_pdivrMr //.
by rewrite (ltr_pM2l he) ltrDl.
Qed.

Theorem giusti_3_6_translate_lp (f : X -> R) : L f ->
  forall eps, 0 < eps -> exists d, 0 < d /\ forall z, NX z < d ->
    L (diff (tau z f) f) /\ N (diff (tau z f) f) < eps.
Proof.
move=> hf eps he.
have hSmall : 0 < eps/3 by rewrite divr_gt0 ?ltr0n.
have hRadon := @euclidean_radon_norm_presentation R n Leb hm (@euclidean_lebesgue_radon R n).
have [w [hW [hWL hNear]]] := @gt_7_2_compact_continuous_dense R E Leb hm hRadon p
  f (eps/3) hp hSmall hf.
have [d [hd hD]] := @giusti_3_6_translate_compact_in_lp w hW hWL (eps/3) hSmall.
exists d; split=> // z hz.
have hHF := (shift f z hf).1.
split; first exact: (sub _ _ hHF hf).
pose a := diff (tau z f) (tau z w).
pose b := diff (tau z w) w.
pose c := diff w f.
have hWF := sub w f hWL hf.
have hFW := sub f w hf hWL.
have hWA := (shift w z hWL).1.
have hA : L a := sub _ _ hHF hWA.
have hBL : L b := sub _ _ hWA hWL.
have hAB := @total_scalar_lp_add R T Leb hm p%:E a b hA hBL.
have e : diff (tau z f) f = (fun x => a x+b x+c x).
  by apply: funext=> x; rewrite /a /b /c !addrA !subrK.
have eNorm : N (diff f w) = N c.
  have eq : diff f w = (fun x => (-1)*(w x-f x)) by apply: funext=> x; rewrite mulN1r opprB.
  by rewrite eq (function_seminorm_scale hNorm _ hWF) normrN normr1 mul1r.
have eA : N a = N c.
  by rewrite -eNorm; exact: (shift (diff f w) z hFW).2.
rewrite e.
apply: le_lt_trans (function_seminorm_triangle hNorm hAB hWF) _.
apply: le_lt_trans (lerD (function_seminorm_triangle hNorm hA hBL) (lexx _)) _.
have hSum := ltrD (ltrD hNear (hD z hz)) hNear.
have e3 : eps/3+eps/3+eps/3 = eps.
  have e3 : eps/3+eps/3+eps/3 = eps*(3/3) by ring.
  by rewrite e3 divff ?mulr1.
by rewrite eA -e3.
Qed.
End BoundaryInwardTranslationContinuity.
