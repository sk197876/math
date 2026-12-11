(** Giusti (2003), Theorem 3.7, p. 92, exponent p = 1.
    Integrate the absolute first partial along each coordinate line.
    The fundamental theorem of calculus and Fubini give the inputs of
    the Gagliardo estimate, including their actual first moments. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology normedtype.
From Federer Require Import LebesgueScalarMeasure NormMetricScaleContinuity NormMetricContinuity GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanCoordinateMetric EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanDistributionMeasureContext
  InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormClassOneDirectionalField NormClassZeroTopology
  Hom FiniteCoordinates EllipticScalarGradient SmoothCompactSet RealMetricBackground LocalUniquenessExample
  CompactSupportFunctionUP CompactMaximum MeasureUP MeasurableFunctionUP MeasureIntegralUP
  BorelRegularMeasureUP BorelFunctionBasic SobolevTaylorMeasurability
  SummableRealFunctionUP EllipticGradientTestBound RadialHolderExtensionPolar RealPower
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import PotentialLpHolder.
From Giusti2003 Require Import SobolevMorreyActualGradient SobolevOmittedCoordinate SobolevCoordinateMarginal
  SobolevCoordinatePrimitive SobolevGagliardo SobolevSubcriticalLone.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevSubcriticalLoneTheorem.
Variables (R : realType) (n : nat).
Local Notation m := (n.+2).
Local Notation pStar := ((m%:R : R)/(n.+1)%:R).
Local Notation X := (R_n R m).
Local Notation H := (Hom X R^o).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@elliptic_scalar_gradient_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E n := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb n := (@euclidean_lebesgue_measure R n).
Local Notation hLeb n := (@euclidean_lebesgue_is_measure R n).
Local Notation RT := (real_line_metric R).
Local Notation ST := (real_norm_metric_space GS).
Local Notation XT := (real_norm_metric_space GX).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (@lebesgue_scalar_is_measure R).
Local Notation K T := (@compactly_supported_continuous_functions R T).
Local Notation Int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation e := (@coordinate_basis R m).
Local Notation omit := (@giusti_3_3_omit_coordinate R n.+1).
Local Notation insert := (@giusti_3_3_insert_coordinate R n.+1).
Variables (u : X -> R^o) (D : X -> H) (C : set (E m)).
Hypotheses (hU : is_norm_class_one_field NX NS setT u D) (hC : compact C) (hOff : forall x, ~ C x -> u x=0).
Local Notation g := (fun x => inner_norm hH (D x)).

Theorem giusti_3_7_compact_subcritical_lone :
  exists G, Int (Leb m) g G /\ total_scalar_lp (Leb m) pStar%:E u /\
    finite_total_scalar_lp_norm (Leb m) pStar%:E u <= G.
Proof.
have hC0 := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hC.
change (compact ((fun x : X => (x:XT)) @` C)) in hC0; rewrite image_id in hC0.
pose C0 := @Build_smooth_compact_set R X NX GX setT C (fun _ _ => Logic.I) hC0.
have hDOff := @norm_differential_zero_off_compact R X R^o NX NS GX GS C0 u D hOff
  (fun x => @norm_class_one_differential R X R^o NX NS setT u D hU x Logic.I).
have hClosed : closed C := compact_closed (@metric_hausdorff R (E m)) hC.
have hc0 (f : X -> R^o) : norm_class_zero NX NS setT f -> continuous (f : E m -> RT).
  move=> hF x; exact: (continuous_comp
    (continuous_comp (@euclidean_distribution_inner_to_norm R m x)
      (@norm_class_zero_continuous_at R X R^o NX NS GX GS setT f x hF Logic.I))
    (@scalar_norm_to_line_continuous R (f x))).
have hOffK (f : X -> R) : continuous (f : E m -> RT) -> (forall x, ~ C x -> f x=0) -> K (E m) f.
  move=> hFC hZero; split; first exact hFC.
  exact: (@real_function_compact_support_in_closed_set R (E m) f C hC hClosed hZero).
have hP : 0 < ((n.+1)%:R : R) by rewrite ltr0n.
have hPStar : 1 < pStar by rewrite ltr_pdivlMr // mul1r ltr_nat.
have hPStar0 := lt_trans (@ltr01 R) hPStar.
have hUC := hc0 u (norm_class_one_zero hU).
have hAbsC (f : X -> R^o) : continuous (f : E m -> RT) -> continuous (fun x : E m => (`|f x| : RT)).
  move=> hf.
  have hAbs : continuous (fun z : RT => (`|z| : RT)).
    apply: (@metric_fixed_lipschitz_continuous R RT RT _ 1 ler01)=> x y.
    rewrite !real_line_metric_distanceE mul1r.
    exact: (@real_norm_change_bound R R^o NS GS x y).
  move=> x.
  exact: (@continuous_comp (E m) RT RT f (fun z => (`|z| : RT)) x (hf x) (hAbs (f x))).
have hUK : K (E m) (fun x => `|u x|).
  apply: (@hOffK (fun x => `|u x|)).
  - exact: (@hAbsC u hUC).
  by move=> x hx; rewrite (@hOff x hx) normr0.
have [hG [hg0 hgB]] := @giusti_3_8_actual_gradient_length R m u D hU.
have hGK : K (E m) g.
  apply: (@hOffK g).
  - exact: (@hc0 g hG).
  by move=> x hx; rewrite (hDOff x hx) inner_norm0.
pose G := @euclidean_lebesgue_integral R m g.
have hGI := @euclidean_lebesgue_integral_represents R m g hGK.
have hG0 : 0 <= G.
  by move: (@total_integral_nonnegative R (E m) (Leb m) _ _ (hLeb m) hg0 hGI); rewrite lee_fin.
pose gi i x := `|D x (e i)|.
have hgK i : K (E m) (gi i).
  apply: (@hOffK (gi i)).
  - apply: (@hAbsC (fun x => D x (e i))).
    apply: (@hc0 (fun x => D x (e i))).
    exact: (@norm_class_one_directional_continuous R X R^o NX NS GX GS setT u D (e i) hU).
  by move=> x hx; rewrite /gi (hDOff x hx) hom_zeroE normr0.
pose a_i i := @euclidean_lebesgue_integral R m (gi i).
have hai i := @euclidean_lebesgue_integral_represents R m (gi i) (hgK i).
have hAi i : 0 <= a_i i <= G.
  apply/andP; split.
  - by move: (@total_integral_nonnegative R (E m) (Leb m) _ _ (hLeb m) (fun x => normr_ge0 _) (hai i)); rewrite lee_fin.
  apply: (@elliptic_total_integral_le R (E m) (Leb m) (hLeb m) _ _ _ _ (hai i) hGI)=> x.
  by move: (hgB x (e i)); rewrite euclidean_coordinate_unit_norm mulr1.
have hMarginal i : exists F : E n.+1 -> R, K (E n.+1) F /\
    (forall x, Int L1 (fun t => gi i (insert i x t)) (F x)) /\ Int (Leb n.+1) F (a_i i).
  have [F [hF [hLine hTotal]]] := @giusti_3_7_compact_coordinate_marginal R n.+1 i (gi i) (hgK i).
  exists F; split=> //; split=> //; exact: hTotal _ (hai i).
have [F hF] := choice hMarginal.
have hF0 i x : 0 <= F i x.
  by move: (@total_integral_nonnegative R R L1 _ _ hL1 (fun t => normr_ge0 _) ((hF i).2.1 x)); rewrite lee_fin.
have hFx i x : `|u x| <= F i (omit i x).
  have hImage := continuous_compact (continuous_subspaceT (@euclidean_coordinate_continuous R m i)) hC.
  have [B hB] := @filter_ex _ _ proper_pinfty_nbhs _ (compact_bounded hImage).
  pose L := Num.max 1 B.
  have hL : 0 < L by apply: lt_le_trans (@ltr01 R) _; rewrite le_max lexx.
  have hCOut (y : E m) : L < `|y i| -> ~ C y.
    move=> hy hCy.
    have hb := hB (y i) (imageP (fun z : E m => (z i : R^o)) hCy).
    have hBL : B <= L by rewrite le_max lexx orbT.
    by move: (le_trans hb hBL); rewrite (lt_geF hy).
  pose z := insert i (omit i x) 0.
  have hZ : z i=0 by rewrite /z /giusti_3_3_insert_coordinate ffunE unlift_none.
  have hLine := (hF i).2.1 (omit i x).
  have eL : (fun t => `|D (z+t*:e i) (e i)|) = fun t => gi i (insert i (omit i x) t).
    by apply: funext=> t; rewrite /gi /z giusti_3_7_insert_coordinate_line.
  have h := @giusti_3_7_coordinate_primitive_bound R m i u D hU z (x i) (F i (omit i x)) L
    hL hZ (fun y hy => conj (@hOff y (hCOut y hy)) (@hDOff y (hCOut y hy))) ltac:(by rewrite eL).
  by move: h; rewrite /z giusti_3_7_insert_coordinate_line giusti_3_3_insert_coordinate_identity.
pose f x := real_power `|u x| pStar.
have hKp : K (E m) f := @giusti_3_3_compact_positive_power R (E m) _ _ hUK (fun x => normr_ge0 _) hPStar0.
pose a := @euclidean_lebesgue_integral R m f.
have hI := @euclidean_lebesgue_integral_represents R m f hKp.
have ha : 0 <= a.
  by move: (@total_integral_nonnegative R (E m) (Leb m) _ _ (hLeb m) (fun x => real_power_nonnegative _ _) hI); rewrite lee_fin.
have hM : @is_measure_measurable_function R (E m) ST (Leb m) (total_scalar_function u).
  exact: (@sobolev_borel_scalar_norm_measurable R (E m) (Leb m) (hLeb m)
    (@borel_regular_borel_measurable R (E m) (Leb m) (hLeb m) (@euclidean_lebesgue_borel_regular R m)) u
    (continuous_borel_function hUC)).
have [hLp hNorm] := @gt_scalar_lp_of_power R (E m) (Leb m) (hLeb m) pStar u a (ltW hPStar) ha hM hI.
exists G; split=> //; split=> //; rewrite hNorm.
apply: (@giusti_3_7_lone_from_coordinate_marginals R n u F a G a_i ha hG0 hAi hI _ hF0 hFx (fun i => (hF i).2.2)).
move=> i; apply: (@giusti_3_3_compact_positive_power R (E n.+1) (F i) _ (hF i).1 (hF0 i)).
by rewrite invr_gt0.
Qed.
End SobolevSubcriticalLoneTheorem.
