(** Federer (1969), 4.3.15, p. 455. The translated cutoff
    and a spatial test have a compact representative on the
    whole time-space product. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormRegularityOperations NormFiniteLinearBound
  NormBoundedLinearTopology NormClassZeroWhole NormCompactFunctionBound
  InnerNorm InnerNormInequalities HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates FiniteNormMetricCompactness EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanCartesianMap
  EuclideanBoundedCartesianProduct ExteriorGrading ExteriorMaps ExteriorMapScaling AlternatingForms AlternatingZero
  AlternatingDual AlternatingPairing AlternatingProduct ScalarCoefficients ZeroFormScalarProduct
  CurrentSpaces CurrentCoefficientNorms CurrentCartesianDomain CurrentCartesianProjections
  CurrentCartesianPointInclusion CurrentCartesianPointSlice CurrentPushforwardDirac
  CurrentClassOneMapDifferential CurrentMapDifferential CurrentCylinderMaps CurrentCylinderProductFubini
  SmoothCurrentFormProduct SmoothTestSpaces SmoothTestEvaluation SmoothCompactSet SmoothTestSubspaces
  SmoothFunctionSupport ModuleQuotient LinearSubspaceRepresentationUP
  SmoothFormPullbackUP SmoothFormPullbackSealed SmoothFormPullbackSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderMixedTest.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X d := (R_n R d).
Local Notation Z := (X n.+1).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hN d)).
Local Notation U d := (fun _ : X d => True).
Local Notation hU d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (N d) x).
Local Notation AB := (@euclidean_cartesian_set R 1 n (U 1) (U n)).
Local Notation hAB := (@current_cartesian_domain_open R 1 n (U 1) (U n)
  (hU 1) (hU n)).
Local Notation DT d m := (@current_test_space R h2 d (U d) (hU d) m).
Local Notation DP m := (@current_test_space R h2 n.+1 AB hAB m).
Local Notation EP m := (@current_smooth_space R h2 n.+1 AB hAB m).
Local Notation hE d m := (@current_smooth_space_laws R h2 d (U d) (hU d) m).
Local Notation hEP m := (@current_smooth_space_laws R h2 n.+1 AB hAB m).
Local Notation evX d m := (@current_smooth_value R h2 d (U d) (hU d) m).
Local Notation evP m := (@current_smooth_value R h2 n.+1 AB hAB m).
Local Notation valD d m := (@current_test_value R h2 d (U d) (hU d) m).
Local Notation p := (@euclidean_first_block_map R 1 n).
Local Notation q := (@euclidean_last_block_map R 1 n).
Local Notation Q := (@euclidean_last_injection_map R 1 n).
Local Notation qImage := (fun (z : Z) (_ : AB z) => Logic.I).
Local Notation qSmooth := (@current_cartesian_last_projection_smooth R 1 n
  (U 1) (U n) (hU 1) (hU n)).
Variable u : X n.
Local Notation F := (@current_cylinder_height_map R n u).
Local Notation Ahead := (hom_comp F q - p).

Local Lemma cylinder_height_difference_smooth :
  norm_class_all_orders (hN n.+1) (hN 1) AB Ahead.
Proof.
move=> k; apply: (@norm_class_linear R Z (X 1) (N n.+1) (N 1)
  (hN n.+1) (hN 1) AB Ahead k hAB).
exact: (norm_finite_linear_bounded (hN n.+1) (hN 1) (@coordinate_basisP R n.+1) Ahead).
Qed.

Local Lemma cylinder_compact_coordinate_bound d (K : smooth_compact_set (hN d) (U d)) :
  exists a : R, forall x, smooth_compact_carrier K x -> N d x <= a.
Proof.
have hId : continuous (fun x : M d => x) by move=> x; exact: cvg_id.
have [a [_ hB]] := @norm_class_zero_compact_bounded R (X d) (X d)
  (N d) (N d) (hN d) (hN d) setT (smooth_compact_carrier K)
  (fun x => x) (smooth_compact_is_compact K) (fun _ _ => Logic.I)
  (norm_continuous_whole_class_zero hId).
by exists a.
Qed.

(** This is the compact set on which both test factors in
    the reconstruction of Federer 4.3.15, p. 455, may be nonzero. *)
Local Lemma cylinder_mixed_compact (K : smooth_compact_set (hN 1) (U 1))
    (L : smooth_compact_set (hN n) (U n)) :
  @compact (M n.+1) [set z | smooth_compact_carrier K (Ahead z) /\
    smooth_compact_carrier L (q z)].
Proof.
have [a hA] := cylinder_compact_coordinate_bound L.
have [b hB] := cylinder_compact_coordinate_bound K.
have [c [hC0 hC]] := norm_finite_linear_bounded (hN n) (hN 1)
  (@coordinate_basisP R n) F.
have hBack : continuous (Ahead : M n.+1 -> M 1).
  apply: norm_bounded_linear_continuous.
  exact: (norm_finite_linear_bounded (hN n.+1) (hN 1)
    (@coordinate_basisP R n.+1) Ahead).
have hQ : continuous (q : M n.+1 -> M n).
  apply: norm_bounded_linear_continuous.
  exact: (norm_finite_linear_bounded (hN n.+1) (hN n)
    (@coordinate_basisP R n.+1) q).
have hKClosed := compact_closed (@metric_hausdorff R (M 1)) (smooth_compact_is_compact K).
have hLClosed := compact_closed (@metric_hausdorff R (M n)) (smooth_compact_is_compact L).
have hClosed : @closed (M n.+1)
    (Ahead @^-1` smooth_compact_carrier K `&` q @^-1` smooth_compact_carrier L).
  apply: closedI.
  - exact ((@continuous_closedP (M n.+1) (M 1) Ahead).1 hBack
      (smooth_compact_carrier K) hKClosed).
  exact ((@continuous_closedP (M n.+1) (M n) q).1 hQ
    (smooth_compact_carrier L) hLClosed).
pose B : set (M n.+1) := [set z | N n.+1 z <= c*a+b+a].
have hBall : @compact (M n.+1) B :=
  @finite_norm_metric_ball_compact R Z (N n.+1) (hN n.+1) n.+1
    (@coordinate_basis R n.+1) (@coordinate_basisP R n.+1) (c*a+b+a).
apply: (@subclosed_compact (M n.+1) _ B hClosed hBall)=> z [hz hq].
have hRecompose : p z = F (q z)-Ahead z.
  change (p z = F (q z)-(F (q z)-p z)).
  by rewrite opprB addrCA subrr addr0.
apply: (le_trans (@euclidean_block_norm_triangle R 1 n z)).
have hFx := hC (q z).
have hX := hA (q z) hq.
have hY := hB (Ahead z) hz.
have hFp : N 1 (F (q z)) <= c*a.
  exact: le_trans hFx (ler_wpM2l hC0 hX).
have hp : N 1 (p z) <= c*a+b.
  rewrite hRecompose.
  apply: (le_trans (real_seminorm_triangle (hN 1).1 _ _)).
  by rewrite inner_normN; exact: lerD hFp hY.
exact: lerD hp hX.
Qed.

(** Source for [current_cylinder_mixed_test]: the original
    test obtained by multiplying the translated scalar cutoff
    by the spatial test, in the second assertion of Federer
    4.3.15, p. 455. Its restriction to each time fibre uses
    the point-pullback identity of 4.1.8, p. 362. *)
Lemma current_cylinder_mixed_test (psi : DT 1 0) (phi : DT n j) :
  exists theta : DP j, forall z x,
    valD n j (@current_cylinder_parameter_test R h2 n j z theta) x =
      zero_form_value (valD 1 0 psi (F x-z)) *: valD n j phi x.
Proof.
pose PB := @SmoothFormPullback.operator R h2 n.+1 1 0 AB (U 1) hAB (hU 1)
  Ahead (fun _ _ => Logic.I) cylinder_height_difference_smooth.
pose PQ := @SmoothFormPullback.operator R h2 n.+1 n j AB (U n) hAB (hU n)
  q qImage qSmooth.
pose alpha := PB (smooth_test_inclusion (hE 1 0) psi).
pose beta := PQ (smooth_test_inclusion (hE n j) phi).
pose gamma := @smooth_current_form_product R h2 n.+1 0 j AB hAB alpha beta.
have [K hK] := smooth_test_support_bound (hE 1 0) psi.
have [L hL] := smooth_test_support_bound (hE n j) phi.
pose D := @Build_smooth_compact_set R Z (N n.+1) (hN n.+1) AB
  [set z | smooth_compact_carrier K (Ahead z) /\ smooth_compact_carrier L (q z)]
  (fun _ _ => conj Logic.I Logic.I) (@cylinder_mixed_compact K L).
have hGamma : smooth_compact_support_subspace (hEP j) gamma.
  exists D.
  apply: (smooth_function_compact_support_iff (hEP j) D gamma).2=> z hz.
  have hDomain : AB z := conj Logic.I Logic.I.
  change (evP (0+j)%N gamma z = 0).
  rewrite /gamma (@smooth_current_form_product_values R h2 n.+1 0 j AB hAB
    alpha beta z hDomain).
  case: (pselect (smooth_compact_carrier K (Ahead z)))=> hKz.
  - have hOff : ~ smooth_compact_carrier L (q z) by move=> hLz; exact: hz (conj hKz hLz).
    have hV := @smooth_form_pullback_zero_off_compact R h2 n.+1 n j
      AB (U n) hAB (hU n) q qImage qSmooth
      (smooth_test_inclusion (hE n j) phi) L hL z hDomain hOff.
    by rewrite /beta /PQ hV
      (bil0r (@form_wedge_bilinear R h2 Z R^o _ (scalar_bilinear R) 0 j)).
  have hV := @smooth_form_pullback_zero_off_compact R h2 n.+1 1 0
    AB (U 1) hAB (hU 1) Ahead (fun _ _ => Logic.I) cylinder_height_difference_smooth
    (smooth_test_inclusion (hE 1 0) psi) K hK z hDomain hKz.
  by rewrite /alpha /PB hV
    (bil0l (@form_wedge_bilinear R h2 Z R^o _ (scalar_bilinear R) 0 j)).
have [theta hTheta] := subspace_representation_full (smooth_test_space_laws (hEP j)) hGamma.
exists theta=> z x.
pose i := @current_cartesian_point_inclusion R 1 n z.
pose hI := fun x hx => @current_cartesian_point_inclusion_image R 1 n
  (U 1) (U n) z Logic.I x hx.
pose hIClass := @current_cartesian_point_inclusion_smooth R 1 n (U n) (hU n) z.
have hDiff := @current_cartesian_point_inclusion_differential R 1 n (U n) (hU n)
  z x Logic.I.
have hVal := @current_cartesian_point_slice R h2 1 n j (U 1) (U n)
  (hU 1) (hU n) z Logic.I theta x Logic.I.
rewrite /current_cylinder_parameter_test hVal
  (@smooth_form_pullback_values R n n.+1 j (U n) AB _ _ (evP j) (evX n j)
    i _ (@SmoothFormPullback.laws R h2 n n.+1 j (U n) AB (hU n) hAB i hI hIClass)
    (smooth_test_inclusion (hEP j) theta) x Q Logic.I hDiff).
rewrite hTheta /gamma (@smooth_current_form_product_values R h2 n.+1 0 j AB hAB
  alpha beta (i x) (hI x Logic.I)).
have hZ := hI x Logic.I.
have hAx : Ahead (i x) = F x-z.
  change (F ((@euclidean_block_split R 1 n (euclidean_block_join (z,x))).2)-
    ((@euclidean_block_split R 1 n (euclidean_block_join (z,x))).1) = F x-z).
  by rewrite euclidean_block_joinK.
have hQx : q (i x) = x := current_cartesian_point_inclusion_left_inverse z x.
have hAV : zero_form_value (evP 0 alpha (i x)) =
    zero_form_value (valD 1 0 psi (F x-z)).
  pose L' := @current_map_differential R n.+1 1 AB Ahead (i x).
  have hL' := @current_map_differential_actual R n.+1 1 AB Ahead
    cylinder_height_difference_smooth (i x) hZ.
  rewrite /alpha /PB
    (@smooth_form_pullback_values R n.+1 1 0 AB (U 1) _ _ (evX 1 0) (evP 0)
      Ahead _ (@SmoothFormPullback.laws R h2 n.+1 1 0 AB (U 1) hAB (hU 1)
        Ahead (fun _ _ => Logic.I) cylinder_height_difference_smooth)
      (smooth_test_inclusion (hE 1 0) psi) (i x) L' hZ hL').
  by rewrite current_pullback_zero_coefficient hAx.
have hBV : evP j beta (i x) = A_m_dual (hom_as_linear q) (valD n j phi x).
  rewrite /beta /PQ
    (@smooth_form_pullback_values R n.+1 n j AB (U n) _ _ (evX n j) (evP j)
      q _ (@SmoothFormPullback.laws R h2 n.+1 n j AB (U n) hAB (hU n) q qImage qSmooth)
      (smooth_test_inclusion (hE n j) phi) (i x) q hZ
      (@current_cartesian_last_projection_differential R 1 n (U 1) (U n)
        (hU 1) (hU n) (i x) hZ)).
  by rewrite hQx.
rewrite hBV -{1}(zero_form_valueK (evP 0 alpha (i x)))
  original_zero_form_wedge_scalar hAV linearZ.
congr (_*: _); apply: pairing_ext=> eta.
rewrite !A_m_dual_pairing exterior_power_map_composition.
have hComp : linear_comp (hom_as_linear q) (hom_as_linear Q) =1 (@linear_id R (X n)).
  move=> y; exact: euclidean_last_block_injectionK.
by rewrite (@exterior_power_map_ext R (X n) (X n) _ _ hComp j eta)
  exterior_power_map_identity.
Qed.
End CurrentCylinderMixedTest.
