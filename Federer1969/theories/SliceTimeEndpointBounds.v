(** Federer (1969), 4.3.9 (3), p. 446: add the two
    mass bounds in the flat decomposition of the
    difference of the endpoint slices. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentMassSealed CurrentMassBasic CurrentFiniteMassHomogeneity
  CurrentFlatNorm CurrentFlatMassComparison CurrentSupportGeometry
  SmoothCompactSet
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureSubsetIntegral MeasureUpperIntegralMonotone
  MeasureUpperIntegralNonnegative MeasureUpperIntegralSubadditive
  ExtendedRealOrderTopology ExtendedRealPartial PartialExtendedArithmetic PartialExtendedOrderLoci
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_time_flat_boundary_sum_bound]: the
    filling and residual in the definition of the flat norm,
    Federer 4.1.12, p. 367, are the two projected slice terms
    of 4.3.9 (1) and (3), pp. 445–446. *)
Lemma slice_time_flat_boundary_sum_bound (R : realType)
    (h2 : (1 + 1 : R) != 0) N k (U : set (R_n R N))
    (hU : forall x, U x -> norm_domain_interior (inner_norm
      (@euclidean_inner_productP R N)) U x)
    (K : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R N)) U)
    (s : R) (E : @current_space R h2 N U hU k) (W : @current_space R h2 N U hU k.+1) :
  `|s| = 1 ->
  @current_support R h2 N U hU k E `<=` smooth_compact_carrier K ->
  @current_support R h2 N U hU k.+1 W `<=` smooth_compact_carrier K ->
  (@current_flat_norm R h2 N k U hU K (E+s*:@current_boundary R h2 N k U hU W) <=
    @CurrentMass.value R h2 N k U hU E + @CurrentMass.value R h2 N k.+1 U hU W)%E.
Proof.
move=> hs hE hW.
pose MW := @CurrentMass.value R h2 N k.+1 U hU W.
case: (ltP MW (+oo)%E)=> hFin; last first.
  have hTop : MW = +oo%E by apply/le_anti/andP; split; [exact: leey|exact: hFin].
  have hE0 := @current_mass_nonnegative R h2 N k U hU E.
  by rewrite -/MW hTop addey ?leey // gt_eqF // (lt_le_trans ltNy0 hE0).
have hWS : @current_support R h2 N U hU k.+1 (s*:W)
    `<=` smooth_compact_carrier K.
  have hZero : @current_support R h2 N U hU k.+1 0 `<=` smooth_compact_carrier K.
    exact: current_support_zero_subset.
  have hLin := @current_support_linear_subset R h2 N k.+1 U hU K s W 0 hW hZero.
  by rewrite addr0 in hLin.
have hBd := @current_boundary_support_subset R h2 N k U hU (s*:W).
have hEB : @current_support R h2 N U hU k (E+s*:@current_boundary R h2 N k U hU W)
    `<=` smooth_compact_carrier K.
  have hBdK : @current_support R h2 N U hU k (@current_boundary R h2 N k U hU (s*:W))
      `<=` smooth_compact_carrier K.
    by move=> x hx; exact: hWS x (hBd x hx).
  have hLin := @current_support_linear_subset R h2 N k U hU K 1 E
    (@current_boundary R h2 N k U hU (s*:W)) hE hBdK.
  by rewrite scale1r linearZ in hLin.
have hBound := @current_flat_decomposition_lower_bound R h2 N k U hU K
  (E+s*:@current_boundary R h2 N k U hU W) (s*:W) hEB hWS.
have hMass := @current_finite_mass_homogeneous R h2 N k.+1 U hU W s hFin.
by rewrite linearZ addrK hMass hs mul1e in hBound.
Qed.

(** Source for [slice_time_subset_upper_add_bound]: add the two
    projected slice estimates in Federer 4.3.9 (3), p. 446.
    The upper integral comparison uses 2.4.3(2),(6), pp. 81–82. *)
Lemma slice_time_subset_upper_add_bound (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (B : set X)
    (u v w : X -> extended_real_line R) (a b : extended_real_line R) :
  (forall x, (0 <= v x)%E) -> (forall x, (0 <= w x)%E) ->
  (a < +oo)%E -> (b < +oo)%E ->
  measure_almost_everywhere mu [set x | (u x <= v x + w x)%E] ->
  (measure_subset_upper_integral mu B (partial_function_total v) <= a)%E ->
  (measure_subset_upper_integral mu B (partial_function_total w) <= b)%E ->
  (measure_subset_upper_integral mu B (partial_function_total u) <= a+b)%E.
Proof.
move=> hv hw ha hb hu hVa hWb.
pose ext f := partial_function_zero_extension (0 : extended_real_line R) B (partial_function_total f).
have hPos f : (forall x, 0 <= f x)%E ->
    (0 <= measure_upper_integral mu (ext f))%E.
  move=> hf.
  apply: (@measure_upper_integral_nonnegative R X mu hm (ext f)).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> x _.
  case: (pselect (B x))=> hx.
  - exists (f x); split; last exact: hf.
    by rewrite /ext partial_function_zero_extension_on.
  exists 0%E; split; last exact: lexx.
  by rewrite /ext partial_function_zero_extension_off.
have hV0 := hPos v hv.
have hW0 := hPos w hw.
have hFinV : (measure_upper_integral mu (ext v) \is a fin_num).
  rewrite (ge0_fin_numE hV0); exact: le_lt_trans hVa ha.
have hFinW : (measure_upper_integral mu (ext w) \is a fin_num).
  rewrite (ge0_fin_numE hW0); exact: le_lt_trans hWb hb.
pose c := fine (measure_upper_integral mu (ext v)).
pose d := fine (measure_upper_integral mu (ext w)).
have hc : measure_upper_integral mu (ext v) = c%:E by rewrite /c fineK.
have hd : measure_upper_integral mu (ext w) = d%:E by rewrite /d fineK.
have hValSum : extended_add (measure_upper_integral mu (ext v))
    (measure_upper_integral mu (ext w)) = Some ((c+d)%:E).
  by rewrite hc hd /extended_add -EFinD.
have hSum := @measure_upper_integral_subadditive R X mu hm (ext v) (ext w) (c+d)%:E
  hValSum (ltry _).
have hLe : measure_almost_everywhere mu
    (partial_extended_le_locus (ext u) (partial_extended_function_add (ext v) (ext w))).
  apply: (measure_almost_everywhere_mono hm _ hu)=> x hx.
  case: (pselect (B x))=> hBx.
  - exists (u x),(v x+w x)%E; split.
    + by rewrite /ext partial_function_zero_extension_on.
    split; last exact: hx.
    apply/partial_extended_function_add_graph; exists (v x),(w x); split.
    + by rewrite /ext partial_function_zero_extension_on.
    split; first by rewrite /ext partial_function_zero_extension_on.
    by rewrite /extended_add (ge0_adde_def (hv x) (hw x)).
  exists 0%E,0%E; split.
  - by rewrite /ext partial_function_zero_extension_off.
  split; last exact: lexx.
  apply/partial_extended_function_add_graph; exists 0%E,0%E; split.
  - by rewrite /ext partial_function_zero_extension_off.
  split; first by rewrite /ext partial_function_zero_extension_off.
  have hZero : (0 <= (0 : \bar R))%E := lexx _.
  by rewrite /extended_add (ge0_adde_def hZero hZero) add0e.
apply: (le_trans (measure_upper_integral_monotone hm hLe)).
apply: (le_trans hSum).
by rewrite EFinD -hc -hd; exact: leeD hVa hWb.
Qed.
