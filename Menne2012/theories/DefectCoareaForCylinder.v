(** Menne (2012), proof of 5.7(7), p. 31.
    Combine the comparison of the Jacobian measure
    on the good region with coarea in a bounded
    cylinder over a Borel base set. The fibre
    multiplicity bounds are the geometric input. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  HilbertFormCompactness NormMetric Hom EuclideanProjectionMetric EuclideanProjectionSpace
  OrthogonalInjectionSpaces HausdorffMeasure RectifiableSetUP
  TopologicalBorel BorelFamilyBasic BorelFunctionUP ContinuousBorelPreimages MeasureUP MeasureBasic
  MeasureFiniteAdditivity MeasureAlmostUP RadonMeasureUP RadonBorelRegularity
  BorelRegularMeasureUP CharacteristicFunctionSealed.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries.
From Menne2012 Require Import ApproximationBadSet DefectProjectionJacobian
  DefectGoodRegionJacobian NaturalFibreMultiplicity FibreDensityMeasurability
  DefectAmbientCoarea DefectCoareaFibreIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DefectCoareaForCylinder.
Variables (R : realType) (m n : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm P)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation HY := (@hausdorff_measure R Y m).
Variable p : orthogonal_projection_metric_space R n m.
Local Notation pmap := (euclidean_projection_linear p).
Local Notation L := (hom_of_linear pmap).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).
Local Notation nu := (menne_defect_jacobian_measure L V).
Local Notation density := (@menne_natural_density_value R XN mu m).
Variables (variation : set X -> \bar R) (cylinder : set X) (r epsilon : R).
Local Notation Good := (menne_approximation_good_set mu variation
  (menne_defect_tilt_measure L V) m cylinder r epsilon).
Local Notation c := (1-m%:R*epsilon^+2).

Theorem menne_defect_coarea_for_cylinder (Q : nat) (D B K : set X)
    (W full short : set Y) (h l : R) :
  (m <= n)%N -> is_integral_varifold V -> (0 < Q)%N ->
  0 < r -> 0 <= epsilon -> 0 < c ->
  borel_set D -> borel_set B -> B `<=` D -> D `<=` K -> compact K ->
  (D `\` B) `<=` Good ->
  borel_set W -> is_measure_m_rectifiable HY m W -> measure_measurable HY W ->
  measure_measurable HY full -> measure_measurable HY short ->
  HY full = h%:E -> HY short = l%:E ->
  measure_almost_everywhere_on HY W [set y |
    (@menne_natural_fibre_sum R X Y pmap ((D `\` B) `&` (pmap @^-1` W)) density y <=
      ((Q%:R : R) * (@CharacteristicFunction.value R Y full y) +
        ((Q%:R : R)-1) * (@CharacteristicFunction.value R Y short y))%:E)%E] ->
  ((c%:E * mu (D `&` (pmap @^-1` W))) <=
    mu (B `&` (pmap @^-1` W)) + ((Q%:R : R) * h + ((Q%:R : R)-1) * l)%:E)%E.
Proof.
move=> dimension integral_V positive_Q positive_r nonnegative_e positive_c
  borel_D borel_B inside_B inside_K compact_K good_D
  borel_W rectifiable_W meas_W meas_full meas_short mass_full mass_short count_bound.
pose E := (D `\` B) `&` (pmap @^-1` W).
pose F := B `&` (pmap @^-1` W).
have [measure_mu radon_mu] := allard_3_1 integral_V.1.
have measure_Y := @hausdorff_measure_is_measure R Y m.
have cont_p : continuous (pmap : X -> Y) := @euclidean_projection_continuous R n m p.
have borel_preimage : @borel_set X ((pmap : X -> Y) @^-1` W).
  exact: (@continuous_borel_preimage X Y (pmap : X -> Y) cont_p W borel_W).
have borel_E : borel_set E.
  apply: (@borel_family_binary_intersection _ setT _ (borel_sets_family X)); last exact: borel_preimage.
  exact: borel_set_difference borel_D borel_B.
have subset_E_K : E `<=` K by move=> x [[hx _] _]; exact: inside_K hx.
have subset_E_good : E `<=` Good by move=> x [hx _]; exact: good_D hx.
have coarea := @menne_defect_integral_ambient_coarea R m n p V dimension integral_V E K W
  borel_E subset_E_K compact_K rectifiable_W meas_W (fun x hx => hx.2).
have integral_bound := @menne_defect_coarea_fibre_integral_bound R Y HY Q W full short
  (@menne_natural_fibre_sum R X Y pmap E density) (nu E) h l
  measure_Y positive_Q mass_full mass_short meas_full meas_short coarea count_bound.
have lower := @menne_defect_good_region_jacobian R m n L V variation cylinder r epsilon
  dimension (integral_varifold_rectifiable integral_V) (orthogonal_projection_map_projection p)
  positive_r nonnegative_e positive_c E subset_E_good.
have measurable_E := @borel_regular_borel_measurable R X mu measure_mu
  (radon_borel_regular measure_mu radon_mu) E borel_E.
have disjoint_EF x : E x -> F x -> False by move=> [[_ hx] _] [hf _]; exact: hx hf.
have eq_parts : D `&` (pmap @^-1` W) = E `|` F.
  apply/seteqP; split=> x.
  - move=> [hxD hxW]; case: (pselect (B x))=> hxB; [right | left]; by split=> //; split.
  - by move=> [[[hxD _] hxW]|[hxB hxW]]; split=> //; exact: inside_B hxB.
have coefficient : c <= 1.
  by rewrite lerBlDr lerDl mulr_ge0 ?ler0n ?sqr_ge0.
have bad_bound : (c%:E * mu F <= mu F)%E.
  have coefficientE : (c%:E <= 1)%E by rewrite lee_fin.
  by have bound := lee_wpmul2r (measure_nonnegative measure_mu F) coefficientE; rewrite mul1e in bound.
rewrite eq_parts (measure_disjoint_union measurable_E disjoint_EF).
have finite_F : mu F \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_mu F)).
  apply: le_lt_trans _ (@radon_compact_finite R X mu radon_mu K compact_K).
  apply: (@measure_mono R X mu measure_mu F K)=> x [hx _].
  exact: (inside_K x (inside_B x hx)).
rewrite muleDr; [|exact: fin_numE | exact: fin_num_adde_defl _ finite_F].
have combined := leeD (le_trans lower integral_bound) bad_bound.
by rewrite [in leRHS]addeC; exact: combined.
Qed.

End DefectCoareaForCylinder.
