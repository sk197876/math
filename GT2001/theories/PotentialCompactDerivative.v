(** Gilbarg and Trudinger (2001), Lemma 7.14, p. 161.
    A smooth compactly supported scalar test has a bounded
    differential and vanishes on the end of each sufficiently
    long ray from the pole. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerNormInequalities InnerMetric EuclideanDistributionMeasureContext
  HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample NormClassOneUP
  NormClassOneDirectionalField NormCompactFunctionBound
  Hom FiniteCoordinates FieldCoordinateExpansion EuclideanCoordinateMetric
  ProjectedThickeningBounds SmoothCompactSet.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialCompactDerivative.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation XT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Local Notation ex := (@coordinate_basis R n).
Variable K : smooth_compact_set GX setT.
Local Notation C := (smooth_compact_carrier K).
Variable u : X -> R^o.
Variable D : X -> Hom X R^o.
Hypotheses (hD : is_norm_class_one_field NX NS setT u D)
  (hU0 : forall x, ~ C x -> u x = 0).

Lemma gt_7_14_derivative_zero_off_compact x :
  ~ C x -> D x = 0.
Proof.
exact: (@norm_differential_zero_off_compact R X R^o NX NS GX GS K u D hU0
  (fun y => @norm_class_one_differential R X R^o NX NS setT u D hD y Logic.I) x).
Qed.

Theorem gt_7_14_compact_derivative_bound :
  exists M : R, 0 <= M /\ forall x v, `|D x v| <= M*NX v.
Proof.
have hM (i : 'I_n) : exists M : R, 0 < M /\ forall x, C x -> `|D x (ex i)| <= M.
  exact: (@norm_class_zero_compact_bounded R X R^o NX NS GX GS setT C
    (fun x => D x (ex i)) (smooth_compact_is_compact K) (fun _ _ => Logic.I)
    (@norm_class_one_directional_continuous R X R^o NX NS GX GS setT u D (ex i) hD)).
have [M hBounds] := choice hM.
pose B := \sum_(i < n) M i.
have hB : 0 <= B by apply: sumr_ge0=> i _; exact: ltW (hBounds i).1.
exists B; split=> // x v.
case: (pselect (C x))=> hx; last by rewrite gt_7_14_derivative_zero_off_compact // hom_zeroE normr0 mulr_ge0 ?inner_norm_nonnegative.
have e : D x v = \sum_(i < n) v i * D x (ex i).
  have h := congr1 (hom_as_linear (D x)) (@field_coordinate_expansion R n v).
  rewrite linear_sum hom_as_linearE in h.
  rewrite -{1}h; apply: eq_bigr=> i _; by rewrite linearZ hom_as_linearE.
rewrite e /B mulr_suml.
apply: le_trans (ler_norm_sum _ _ _) _.
apply: ler_sum=> i _.
rewrite normrM mulrC.
have hC := @euclidean_coordinate_norm_bound R n i v.
have hMi := (hBounds i).2 x hx.
apply: le_trans (@ler_wpM2r R _ (normr_ge0 (v i)) _ _ hMi) _.
exact: (@ler_wpM2l R (M i) (ltW (hBounds i).1) _ _ hC).
Qed.

Theorem gt_7_14_long_ray_cutoff x :
  exists L : R, 0 < L /\
    (forall w, NX w = 1 -> u (x+L*:w) = 0) /\
    (forall y, L < NX y -> D (x+y) = 0).
Proof.
have hCT : @compact T C.
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R n))
    (smooth_compact_is_compact K).
  change (@compact T ((fun x : X => x) @` C)) in h.
  by rewrite image_id in h.
have [r [hr hR]] := @euclidean_compact_inner_norm_bound R n C hCT.
pose L := r+NX x+1.
have hL : 0 < L.
  rewrite /L addrC.
  exact: ltr_pwDl (@ltr01 R) (addr_ge0 (ltW hr) (inner_norm_nonnegative hX x)).
have hInside y : C (x+y) -> NX y < L.
  move=> hy.
  have e : y = (x+y)+(-x) by rewrite addrAC subrr add0r.
  rewrite {1}e.
  apply: le_lt_trans (inner_norm_triangle hX _ _) _.
  rewrite inner_normN; apply: le_lt_trans (lerD (hR _ hy) (lexx _)) _.
  by rewrite /L ltrDl.
exists L; split=> //; split.
- move=> w hw; apply: hU0=> h.
  have hBad := @hInside (L*:w) h.
  by rewrite inner_normZ (ger0_norm (ltW hL)) hw mulr1 ltxx in hBad.
move=> y hy; apply: gt_7_14_derivative_zero_off_compact=> h.
by have hBad := lt_trans hy (@hInside y h); rewrite ltxx in hBad.
Qed.
End PotentialCompactDerivative.
