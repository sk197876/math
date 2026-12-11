(** Giusti (2003), section 10.2, equation (10.22). Apply the
    half-ball form of Theorem 3.12 to the weak derivatives of
    each gradient coordinate. The continuous representatives of
    consecutive orders retain the signed weak derivative identity,
    and their continuous weak partials are the classical ones. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  NormDifferentialUP NormClassOneUP MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP
  MeasureAlmostUP MeasureAlmostBasic MeasureLpAlmostEquality TotalScalarLpUP TotalScalarLpAlmostEquality TotalScalarCutoff
  SymmetricMultiIndices RealPower.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevTracePoincare MollificationLpRestriction.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryTangentialDerivativeIteration
  BoundaryWeakDerivativeRestriction BoundaryWeakDerivativeAgreement BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryHalfCubeScalarEnergy BoundaryQuadraticSobolevEmbedding
  BoundaryMultiindexSuccessor BoundaryMollificationRestriction BoundaryReflectionLipschitzWeak
  SobolevContinuousWeakDerivative.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryUnitScalarGradientRegularity.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation U r := [set x : E | NX x < r /\ 0 < x ord0].
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation e := (@coordinate_basis R m).
Local Notation coord F i j := (fun x : X => F x (e i) j).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).
Local Notation L W f := (total_scalar_lp (mu W) (2:R)%:E f).
Local Notation AE W P := (measure_almost_everywhere (mu W) P).
Local Notation sq F := (fun x : X => (NH (F x))^+2).
Local Notation l := m./2.
Local Notation d := l.+2.
Local Notation zero := (@gt_zero_coordinate_multiindex m).
Local Notation next a i := (giusti_10_22_successor_multiindex a i).
Variables (A : S_m H R^o 2) (M0 c a : R).
Hypotheses (hMC : 0 < M0) (hc : 0 < c) (ha : 0 < a) (ha1 : a < 1)
  (hA : (symmetric_operator_norm GH.1 NS A <= M0%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w)).
Local Notation TD0 u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => @giusti_10_20_full_cube R n (a^+j*1)) 0%N u F).
Local Notation r := (a^+d.+1).
Local Notation s := (a^+l.+1*r).
Local Notation hr := (@giusti_10_22_common_ball_radius R a ha d).
Local Lemma giusti_10_22_unit_inner_radius : 0 < s.
Proof. by rewrite mulr_gt0 ?exprn_gt0. Qed.
Local Notation hs := giusti_10_22_unit_inner_radius.
Local Notation hU t ht := (@giusti_3_4_open_upper_interior R n t ht).

Theorem giusti_10_22_unit_continuous_gradient_coordinates :
  exists C : R, 0 <= C /\ forall (u : X -> Y) (F : X -> H) b,
    TD0 u F -> I (Q 1) (sq F) b ->
    forall i j, exists (v : X -> R^o) (Dv : X -> Hom X R^o),
      AE (U s) [set x : E | v x=coord F i j x] /\
      norm_class_zero NX NS setT v /\
      is_norm_class_one_field NX NS (U s) v Dv /\
      (forall x, `|v x| <= C*real_power b (2:R)^-1) /\
      (forall x h, `|Dv x (e h)| <= C*real_power b (2:R)^-1).
Proof.
have [C1 [hC1 hFamily]] := @giusti_10_22_unit_half_cube_scalar_energies R n k A M0 c a
  hMC hc ha ha1 hA hRank d.
have [C2 [Ct [hC2 [_ hS]]]] := @giusti_3_12_half_ball_quadratic_embedding R n r a hr ha ha1.
exists (C2*C1); split; first exact: mulr_ge0 hC2 hC1.
move=> u F b hData hb i j.
have [G [hG eG0]] := @hFamily u F b hData hb i j.
have hWeak q (alpha : symmetric_indices m q) l0 : (q < d)%N ->
    has_weak_derivative (hU r hr) (gt_one_coordinate_multiindex l0) (@G q alpha) (@G q.+1 (next alpha l0)).
  move=> hq.
  exact (@giusti_10_22_multiindex_successor R m (U r) (hU r hr) q alpha (next alpha l0) l0
    (coord F i j) (@G q alpha) (@G q.+1 (next alpha l0))
    (esym (@giusti_10_22_successor_multiindexE m q alpha l0))
    (@hG q alpha (ltnW hq)).1 (@hG q.+1 (next alpha l0) hq).1).
pose P := real_power b (2:R)^-1.
pose B := C1*P.
have hB : 0 <= B := mulr_ge0 hC1 (real_power_nonnegative _ _).
have hRep := @hS d G B hB (fun q alpha hqd => (@hG q alpha hqd).2) hWeak.
have hL0 : (0+l < d)%N by rewrite add0n ltnS leqnSn.
have hL1 : (1+l < d)%N by rewrite add1n ltnSn.
have [v [hvAE [hv0 [hvB _]]]] := @hRep 0%N zero hL0.
have [w hw] := choice (fun l0 => @hRep 1%N (next zero l0) hL1).
have hRad : s <= r.
  have h := @ler_wpM2r R r (ltW hr) _ _ (@exprn_ile1 R l.+1 a (ltW ha) (ltW ha1)).
  by rewrite mul1r in h.
have hSub : U s `<=` U r by move=> x [hx hPos]; split=> //; exact: lt_le_trans hx hRad.
have hMeas t (ht : 0 < t) : measure_measurable Leb (U t).
  have eU : half `&` [set x : E | NX x < t]=U t by apply/seteqP; split=> x [hx hy]; split.
  by rewrite -eU; exact: (@giusti_10_3_round_half_patch_measure R n t ht).2.1.
have hLp f g : L (U r) f -> AE (U s) [set x : E | g x=f x] -> L (U s) g.
  move=> hf hEq.
  have hF := (@gt_7_2_zero_extension_lp_isometry R E Leb hm 2 (ler1n R 2) (U r)
    (hMeas r hr) f hf).1.
  have hR := (@giusti_3_6_mollification_restriction_bound R E Leb hm 2 (ler1n R 2) (U s) (hMeas s hs)
    (@total_scalar_cutoff R E (U r) f) f hF (fun x hx => @total_scalar_cutoff_on R E (U r) f x (hSub x hx))).1.
  have he : measure_almost_equal (mu (U s)) (total_scalar_function f) (total_scalar_function g).
    apply: (@measure_almost_everywhere_mono R E (mu (U s)) (hM (U s)) _ _ _ hEq)=> x hx.
    by exists (f x); split=> //; change (g x=f x); exact: hx.
  apply: (@total_scalar_lp_finite_equivalence R E (mu (U s)) (hM (U s)) 2 g).2.
  exact: (@measure_lp_function_almost_equal R E R^o NS GS (mu (U s)) (hM (U s)) 2 _ _
    ((@total_scalar_lp_finite_equivalence R E (mu (U s)) (hM (U s)) 2 f).1 hR) he).
have hvLp := @hLp (@G 0%N zero) v (@hG 0%N zero (leq0n _)).2.1 hvAE.
have hwData l0 : norm_class_zero NX NS setT (w l0) /\ L (U s) (w l0) /\
    has_weak_derivative (hU s hs) (gt_one_coordinate_multiindex l0) v (w l0).
  split; first exact: (hw l0).2.1.
  split.
  - exact: (@hLp (@G 1%N (next zero l0)) (w l0)
      (@hG 1%N (next zero l0) (ltn0Sn l.+1)).2.1 (hw l0).1).
  have hW := @giusti_10_3_weak_derivative_restrict R m (U s) (U r) (hU s hs) (hU r hr)
    hSub 1%N (gt_one_coordinate_multiindex l0) _ _ (@hWeak 0%N zero l0 (ltn0Sn l.+1)).
  apply: (@giusti_10_3_weak_derivative_almost_agreement R m (U s) (hU s hs) (hMeas s hs) 1%N
    (gt_one_coordinate_multiindex l0) _ _ _ _ hW).
  - exact: (@measure_almost_everywhere_mono R E (mu (U s)) (hM (U s)) _ _ (fun x hx => esym hx) hvAE).
  exact: (@measure_almost_everywhere_mono R E (mu (U s)) (hM (U s)) _ _ (fun x hx => esym hx) (hw l0).1).
have [Dv [hV1 hDv]] := @giusti_3_12_continuous_weak_derivative R m (U s) 2 (hU s hs) (hMeas s hs)
  ltac:(by change (is_true ((1%:R : R) < 2%:R)); rewrite ltr_nat) v w hv0 hvLp hwData.
exists v,Dv; split; first by move: hvAE; rewrite (eG0 zero).
split=> //; split=> //; split.
- by move=> x; rewrite -mulrA; exact: hvB.
by move=> x h; rewrite hDv -mulrA; exact: (hw h).2.2.1.
Qed.
End BoundaryUnitScalarGradientRegularity.
