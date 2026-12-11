(** Federer (1969), 4.5.9 (14), p. 493. In the compact
    rectifiable representation of 4.3.8, the field on almost every
    height fibre has the same mass as the original field there. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP
  RealMetricBackground InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  SmoothCompactSet CurrentCoefficientNorms CurrentRectifiableFieldUP
  CurrentRectifiableFieldLocus AssociatedSubspace LipschitzUP
  HausdorffMeasure EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureFiniteClosure MeasureRestriction MeasureApproximateTangentUP
  MeasureApproximateJacobianUP MeasureApproximateJacobian
  MeasureApproximateJacobianLaws
  MeasurableFunctionUP MeasurableFunctionBorel TopologicalBorel
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionUP
  PartialFunctionSourceRestriction PartialFunctionPreimages MappingMultiplicity
  RectifiableSetUP RectifiableCoareaRemainders
  SliceRectifiableZeta SliceRectifiableTwoMeasurable SliceRectifiableTwoFibre
  SliceRectifiableTwoMass SliceRectifiableTwoMassFibre
  SubgraphCoreSectionCritical.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreSectionFibreNorm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N d : nat.
Local Notation m := (d + 1)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation H r := (@hausdorff_measure R X r).
Local Notation hH r := (@hausdorff_measure_is_measure R X r).
Local Notation H1 := (@hausdorff_measure R Y 1).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R 1).
Local Notation VN r := (@current_vector_mass R h2 N r).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Variable xi : X -> exterior_power X m.
Hypothesis hXi : @is_current_rectifiable_field R h2 N m U K xi.
Variable F : X -> Y.
Hypothesis hLip : is_metric_lipschitz setT F.
Hypothesis hLocal : @is_locally_metric_lipschitz R XT YT U F.
Local Notation W := (current_rectifiable_field_locus xi).
Local Notation ff := (slice_rectifiable_fibre_field h2 xi F).
Local Notation zeta := (slice_rectifiable_zeta h2 xi F).
Local Notation J := (slice_rectifiable_jacobian xi F).
Local Notation jac := (measure_approximate_jacobian (measure_restrict (H m) W)
  m 1 (partial_function_source_restrict W (partial_function_total F))).

(** Source for [subgraph_core_section_fibre_norm]: critical heights
    contribute no Hausdorff mass for the compact field in Federer
    4.5.9 (14), p. 493. On the remaining part, the normalized
    contraction has exactly the original mass by 4.3.8(3), p. 445. *)
Lemma subgraph_core_section_fibre_norm (Z : set Y) :
  @is_measure_m_rectifiable R Y H1 1 Z -> measure_measurable H1 Z ->
  (forall x, W x -> Z (F x)) ->
  measure_almost_everywhere Leb [set y : Y |
    measure_almost_everywhere (H d) [set x : X |
      VN d (ff y x) = if pselect (mapping_fibre F W y x) then VN m (xi x)
        else 0]].
Proof.
move=> hZR hZM hRange.
have hW := @current_rectifiable_locus_measurable R h2 N m U K xi hXi.
have hm : (1 <= m)%N by rewrite addn1.
have hExt : is_partial_function_total_extension jac J.
  move=> x j hj.
  have hJ := (measure_approximate_jacobian_graph _ _ _ _ _ _).1 hj.
  have hJ' : has_measure_approximate_jacobian
      (measure_restrict (H m) W) m 1
      (partial_function_source_restrict W (partial_function_total F)) x (J x).
    exact: (xgetPex 0 (ex_intro _ j hJ)).
  exact: (partial_function_single_valued
    ((measure_approximate_jacobian_graph _ _ _ _ _ _).2 hJ') hj).
have hJNonnegative x : 0 <= J x.
  case: (pselect (exists j, partial_function_graph jac x j))
    => [[j hj] | hNone].
  - rewrite (@hExt x j hj); exact: measure_approximate_jacobian_nonnegative hj.
  rewrite /slice_rectifiable_jacobian (xgetPN 0 _) // => j hj; apply: hNone.
  exists j; exact: (measure_approximate_jacobian_graph _ _ _ _ _ _).2 hj.
pose jw (x : X) := if pselect (W x) then J x else 0.
have eJW x (hx : W x) : jw x = J x.
  rewrite /jw; case: pselect => hCase; first reflexivity.
  exfalso; exact: hCase hx.
have hJw := @slice_rectifiable_two_jacobian_measurable R h2 N 1 d U hU K xi hXi
  F hLocal.
pose A := W `&` [set x | jw x = 0].
have hA : measure_measurable (H m) A.
  apply: (measure_measurable_intersection (hH m) hW).
  have hClosed : @closed (real_line_metric R) [set (0 : real_line_metric R)].
    apply: accessible_closed_set1; apply: hausdorff_accessible.
    exact: metric_hausdorff.
  have hPre := @measurable_function_borel_preimage R X (real_line_metric R)
    (H m) (hH m) (partial_function_total jw) hJw [set 0]
    (closed_borel_set hClosed).
  by rewrite partial_function_total_preimage in hPre.
have hAW : A `<=` W by move=> x [].
have hJA : measure_almost_everywhere_on (H m) A [set x | J x = 0].
  apply: (measure_almost_everywhere_on_implication _ _ _).2.
  apply: (measure_almost_everywhere_mono (hH m) _
    (measure_almost_everywhere_true (hH m))) => x _ [hx hJx].
  change (jw x = 0) in hJx.
  by rewrite (eJW x hx) in hJx.
have hCritical := @subgraph_core_section_critical_fibre_null R N m F W A Z J
  hm hLip (current_rectifiable_field_rectifiable hXi) hW hA hAW hZR hZM
  (fun x hx => hRange x (hAW x hx)) hExt hJA.
pose G := [set x | simple (xi x) /\ measure_approximate_tangent_cone hNX
  (measure_restrict (H m) W) m x = [set v | FedererSimple.T (xi x) v]].
pose E := W `\` G.
have hE : H m E = 0%E := current_rectifiable_field_tangent hXi.
have hBad := @rectifiable_coarea_null_source_remainder R N 1 m 1 F E hm hLip hE.
have eH : H1 = Leb.
  apply: funext => D; exact: (@euclidean_hausdorff_spherical_lebesgue R 1 D).1.
rewrite eH in hBad.
have eDegree : (m - 1 = d)%N by rewrite addnK.
rewrite eDegree in hCritical hBad.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hCritical hBad)) => y [hy hz].
pose B := mapping_fibre F A y `|` mapping_fibre F E y.
have hB : H d B = 0%E := measure_null_union (hH d) hy hz.
apply: (measure_null_subset (hH d) _ hB) => x hFalse.
apply: contrapT => hnB; apply: hFalse.
change (VN d (ff y x) = if pselect (mapping_fibre F W y x) then VN m (xi x)
  else 0).
case: pselect => hx; last first.
- have e : ff y x = 0.
    apply/eqP/negP => /negP hNZ; apply: hx.
    exact: (@slice_rectifiable_two_fibre_vanish R h2 N 1 d xi F y x hNZ).
  by rewrite e (real_seminorm_zero (@current_vector_mass_real_norm R h2 N d).1).
have [hxW hFy] := hx.
have hG : G x by apply: contrapT => hnG; apply: hnB; right; split=> //.
have hJ0 : J x != 0.
  apply/eqP => e; apply: hnB; left; split=> //; split=> //.
  change (jw x = 0); by rewrite (eJW x hxW).
have hPos : 0 < J x by rewrite lt_neqAle eq_sym hJ0 hJNonnegative.
have hNZ := @slice_rectifiable_zeta_locus_nonzero R h2 N 1 d xi F x
  (conj hxW (conj hG.1 (conj hG.2 hPos))).
rewrite /slice_rectifiable_fibre_field; case: pselect => hEq.
- exact: (@slice_rectifiable_two_mass_zeta R h2 N 1 d xi F x hNZ).
exfalso; exact: hEq hFy.
Qed.

End SubgraphCoreSectionFibreNorm.
