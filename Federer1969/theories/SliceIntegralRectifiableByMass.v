(** Federer (1969), 4.3.6, p. 443: approximate a rectifiable source
    in mass by integral currents in the same compact index. The
    slice mass bound gives mass approximation of the slices. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology lra.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentMassSealed CurrentMassBasic FlatCurrentsUP NormOpenDomainLaws
  IntegralCurrentClassesUP IntegralCurrentInclusions RectifiableCurrentApproximationUP
  RectifiableImageIntegral RectifiableCurrentMassClosed NormalCurrentsUP
  EuclideanLebesgueDimensions LipschitzUP LipschitzConstant
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionality PartialZeroExtension
  PartialZeroExtensionLaws ExtendedRealOrderTopology ExtendedRealReciprocalBounds
  MapSliceContinuity MapSliceDefinition MapSliceImage
  SlicePropertiesMass SlicePropertiesFlat SliceIntegralMassApproximation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralRectifiableByMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable f : X -> Y.
Hypothesis hLocal : @is_locally_metric_lipschitz R XT YT U f.
Variable K : smooth_compact_set hNX U.
Variable L : R.
Hypothesis hLeast : @is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation M d := (@CurrentMass.value R h2 N d U hU).
Local Notation Flat d := (@is_flat_current R h2 N d U hU).
Local Notation FlatK d := (@is_flat_current_supported_in R h2 N d U hU K).
Local Notation Rect d := (@is_rectifiable_current_supported_in R h2 N d U hU K).
Local Notation Int d := (@is_integral_current_supported_in R h2 N U hU d K).
Local Notation NormK d := (@normal_currents_supported_in R h2 N U hU d K).
Local Notation Slice T hT y := (@map_slice R h2 N n k U hU f hLocal T hT y).
Local Notation At T hT y Z := (@is_map_slice_at R h2 N n k U hU f hLocal T hT y Z).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).

(** Source for [slice_rectifiable_via_mass]: the rectifiable-current
    clause of Federer 4.3.6, p. 443, follows from the integral-current
    clause by the mass closure of 4.1.24, p. 382, and the slice mass
    bound of 4.3.2(2), pp. 438–439. Supporting implication. *)
Lemma slice_rectifiable_via_mass (T : C (k + n)) (hT : Flat (k + n) T) :
  (forall (Q : C (k + n)) (hQ : Flat (k + n) Q), Int (k + n) Q ->
    measure_almost_everywhere Leb [set y |
      At Q hQ y (Slice Q hQ y) /\ Rect k (Slice Q hQ y)]) ->
  Rect (k + n) T ->
  measure_almost_everywhere Leb [set y |
    At T hT y (Slice T hT y) /\ Rect k (Slice T hT y)].
Proof.
move=> hIntegral hR.
have hIF := @rectifiable_current_is_integral_flat_supported R h2 N U hU K
  (k + n) T hR.
have hTK := @integral_flat_current_is_flat_supported R h2 N U hU K
  (k + n) T hIF.
pose delta j : R := ((j.+1%:R)^-1)%R.
have hDelta j : 0 < delta j by rewrite /delta invr_gt0 ltr0n.
have hMassApprox j : exists Q : C (k + n),
    Int (k + n) Q /\ (M (k + n) (T - Q) < (delta j)%:E)%E.
  have [Q [hQ hMass]] := hR (delta j) (hDelta j).
  exists Q; split=> //.
  exact: (@rectifiable_image_approximant_integral R h2 N U hU K (k + n) Q hQ).
have [Q hQ] := choice hMassApprox.
have hQN j : NormK (k + n) (Q j).
  exact: integral_current_normal_supported (hQ j).1.
have hQflat j : Flat (k + n) (Q j).
  exists K; exact: map_slice_normal_flat (hQN j).
pose D j := T - Q j.
have hDK j : FlatK (k + n) (D j) := slice_flat_subtract hTK (hQN j).
have hDflat j : Flat (k + n) (D j) := ex_intro _ K (hDK j).
have hDmass j : (M (k + n) (D j) < +oo)%E := lt_trans (hQ j).2 (ltry _).
pose G j (y : YT) : extended_real_line R := M k (Slice (D j) (hDflat j) y).
have hG0 j y : (0 <= G j y)%E by exact: current_mass_nonnegative.
have hL : 0 <= L ^+ n := exprn_ge0 _ (least_metric_lipschitz_bound hLeast).1.
have hGw j : (partial_function_zero_extension (0 : extended_real_line R) setT
    (partial_function_total (G j))) = partial_function_total (G j).
  apply: partial_function_graph_extensionality=> y z.
  exact: partial_zero_extension_whole_graph.
have hGint j : (measure_upper_integral Leb (partial_function_total (G j))
    <= (L ^+ n * delta j)%:E)%E.
  have h := @slice_mass_upper_integral R h2 N n k U hU f hLocal K L hLeast
    (D j) (hDK j) (hDmass j) (hDflat j).
  rewrite /measure_subset_upper_integral hGw in h.
  apply: le_trans h _.
  rewrite EFinM; apply: lee_wpmul2l; first by rewrite lee_fin.
  exact: ltW (hQ j).2.
have hSmall e : 0 < e -> exists j,
    (measure_upper_integral Leb (partial_function_total (G j)) <= e%:E)%E.
  move=> he.
  have hDen : 0 < L ^+ n + 1 by lra.
  have [j hj] := positive_reciprocal_nat_small (divr_gt0 he hDen).
  exists j; apply: le_trans (hGint j) _.
  rewrite lee_fin.
  have hC : L ^+ n <= L ^+ n + 1 by lra.
  have hStep := ler_wpM2r (ltW (hDelta j)) hC.
  apply: le_trans hStep _.
  apply: le_trans (ler_wpM2l (ltW hDen) (ltW hj)) _.
  by rewrite mulrC divfK // gt_eqF.
have hPoint := @slice_mass_approximation_almost R YT Leb hLeb G hG0 hSmall.
have hTa := @federer_4_3_2_4 R h2 N n U hU f hLocal K L hLeast k T hTK hT.
have hEach j := measure_almost_everywhere_and hLeb
  (hIntegral (Q j) (hQflat j) (hQ j).1)
  (@federer_4_3_2_4 R h2 N n U hU f hLocal K L hLeast k (D j) (hDK j) (hDflat j)).
have hAll := measure_almost_everywhere_countable hLeb (countableP _)
  (fun j (_ : True) => hEach j).
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hTa
    (measure_almost_everywhere_and hLeb hAll hPoint))).
move=> y [[hAt _] [hEvery hPT]]; split=> //.
apply: (@rectifiable_current_mass_closed R h2 N k U hU K).
move=> e he; have [j hj] := hPT e he.
have [[hQA hQR] [hDA _]] := hEvery j Logic.I.
have hEq : D j = -1 *: Q j + T by rewrite /D scaleN1r addrC.
have hDAt := @slice_at_linear R h2 N n U hU f hLocal k (-1)
  (Q j) T (D j) (hQflat j) hT (hDflat j) y _ _ hEq hQA hAt.
exists (Slice (Q j) (hQflat j) y); split=> //.
have hSlices := map_slice_at_eq hDAt.
rewrite scaleN1r addrC in hSlices.
by rewrite -hSlices.
Qed.
End SliceIntegralRectifiableByMass.
