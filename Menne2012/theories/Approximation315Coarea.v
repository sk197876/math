(** Menne (2010), proof of Lemma 3.15(3), p. 393, also used in
    Menne (2012), Lemma 3.14. Exhaust the original open domain
    by relatively compact parts. Sum Federer 3.2.22(3) over
    disjoint increments for the Jacobian measure and each fibre. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness NormMetric
  EuclideanProjectionMetric EuclideanProjectionSpace MetricSubsetBackground
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity MeasureCountableAdditivity MeasureAlmostBasic
  MeasureConullZeroIntegral MeasureIntegralUniqueness RadonBorelRegularity
  BorelRegularMeasureUP
  TotalCountableNonnegativeIntegral NonnegativeSum NonnegativeSumSupport
  NonnegativeSumGrouping
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension TopologicalBorel
  ContinuousBorelPreimages BorelFamilyBasic HausdorffMeasure RectifiableSetUP
  MeasureRectifiableSubset
  EuclideanHausdorffLebesgue EuclideanLebesgueDimensions MappingMultiplicity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement
  AllardLocalVarifolds AllardLocalWeightRegularity.
From Menne2012 Require Import NaturalFibreMultiplicity FibreDensityMeasurability
  Approximation315CoareaCompact.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Approximation315Coarea.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation HK := (@hausdorff_measure R Y k).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Variable p : orthogonal_projection_metric_space R n k.
Local Notation pmap := (euclidean_projection_linear p).
Variable U : set X.
Local Notation G := (@metric_subset R GB (pi @^-1` U)).
Variable V : set G -> \bar R.
Local Notation mu := (@local_varifold_weight R n k U V).
Local Notation nu := (@menne_3_15_local_jacobian_measure R n k p U V).
Local Notation density := (@menne_natural_density_value R XN mu k).
Local Notation fibre_sum A := (@menne_natural_fibre_sum R X Y pmap A density).

(** Source for [menne_3_15_coarea]: Menne (2010), proof of
    Lemma 3.15(3), p. 393. The weighted coarea formula for the
    projection of a local integral varifold follows from
    Federer 3.2.22(3) on the compact cuts. *)
Theorem menne_3_15_coarea (B : set X) (W : set Y) :
  (k <= n)%N -> open U -> is_local_integral_varifold V ->
  borel_set B -> B `<=` U ->
  is_measure_m_rectifiable HK k W -> measure_measurable HK W ->
  (forall x, B x -> W (pmap x)) ->
  is_measure_subset_integral Leb W (partial_function_total (fibre_sum B)) (nu B).
Proof.
move=> dimension open_U integral_V borel_B B_U rectifiable_W meas_HW projected_W.
have [K [O [F [K_laws O_laws F_laws disjoint_F cover_B]]]] :=
  @menne_3_15_compact_partition R n U B open_U borel_B B_U.
have borel_F i := (F_laws i).1.
have F_B i := (F_laws i).2.2.
have F_O i := (F_laws i).2.1.
have [measure_nu borel_nu] := @menne_3_15_local_jacobian_measure_laws
  R n k p U V integral_V.1.
have sum_measure : nu B = nonnegative_sum setT (fun i => nu (F i)).
  rewrite cover_B.
  exact: (measure_sequence_disjoint_additivity measure_nu
    (fun i => borel_nu (F i) (borel_F i)) disjoint_F).
have exists_index x : exists i, B x -> F i x.
  case: (pselect (B x))=> Bx; last by exists 0%N.
  rewrite cover_B in Bx.
  by have [i _ Fx] := Bx; exists i.
have [index index_law] := choice exists_index.
have eq_group i y :
    mapping_fibre pmap B y `&` [set x | index x == i] =
      mapping_fibre pmap (F i) y.
  apply/seteqP; split=> x.
  - by move=> [[Bx px] /eqP <-]; split; first exact: index_law x Bx.
  - move=> [Fx px]; have Bx := F_B i x Fx; split; first by split.
    apply/eqP; case: (eqVneq (index x) i)=> [same|distinct]; first exact: same.
    exfalso; exact: (@disjoint_F (index x) i distinct x (index_law x Bx) Fx).
have sum_fibre :
    (fun y : Y => nonnegative_sum setT (fun i => fibre_sum (F i) y)) = fibre_sum B.
  apply: funext=> y; symmetry.
  rewrite /menne_natural_fibre_sum.
  have density0 x : (0 <= ((density x)%:R : R)%:E)%E by rewrite lee_fin ler0n.
  rewrite (@nonnegative_sum_grouping R X nat (mapping_fibre pmap B y) setT
    index (fun x => (density x)%:R%:E) (fun _ _ => I) (fun x _ => density0 x)).
  by apply: nonnegative_sum_ext=> i _; rewrite eq_group.
have measure_L := euclidean_lebesgue_is_measure R k.
have HK_E : HK = Leb.
  by apply: funext=> S; exact: (euclidean_hausdorff_spherical_lebesgue S).1.
have measurable_W : measure_measurable Leb W by rewrite -HK_E.
pose rho := measure_restrict Leb W.
have measure_rho := measure_restrict_is_measure measure_L W.
have transfer f c := @restricted_integral_zero_extension_iff R Y Leb measure_L W
  (partial_function_total f) c measurable_W.
have integral_piece i : is_measure_integral rho
    (partial_function_total (fibre_sum (F i))) (nu (F i)).
  apply: (transfer _ _).2.
  exact: (@menne_3_15_coarea_compact R n k p U V (K i) (O i) (F i) W
    dimension open_U integral_V (K_laws i).1 (K_laws i).2
    (O_laws i).1 (O_laws i).2 (borel_F i) (F_O i) rectifiable_W meas_HW
    (fun x Fx => projected_W x (F_B i x Fx))).
have integral := @total_countable_nonnegative_integral R Y nat rho measure_rho setT
  (fun i => fibre_sum (F i)) (fun i => nu (F i)) (countableP setT)
  (fun i _ y => nonnegative_sum_nonnegative _ _) (fun i _ => integral_piece i).
rewrite sum_fibre -sum_measure in integral.
exact: (transfer _ _).1 integral.
Qed.

(** Source for [menne_3_15_coarea_null_preimage]: Menne (2010), proof
    of Lemma 3.15(5), pp. 395–396. On the good set, the preimage
    of a Lebesgue-null base set has zero weight, by the coarea
    formula and the lower bound on the projection Jacobian. *)
Theorem menne_3_15_coarea_null_preimage (B : set X) (W D : set Y) (c : R) :
  (k <= n)%N -> open U -> is_local_integral_varifold V ->
  borel_set B -> B `<=` U ->
  is_measure_m_rectifiable HK k W -> measure_measurable HK W ->
  (forall x, B x -> W (pmap x)) ->
  0 < c -> (forall E, borel_set E -> E `<=` B -> (c%:E * mu E <= nu E)%E) ->
  Leb D = 0%E -> mu (B `&` (pmap @^-1` D)) = 0%E.
Proof.
move=> dimension open_U integral_V borel_B B_U rectifiable_W meas_HW projected_W
  c0 lower null_D.
have measure_L := euclidean_lebesgue_is_measure R k.
have regular_L := euclidean_lebesgue_borel_regular R k.
have [H [D_H [borel_H same_D]]] := borel_regular_cover regular_L D.
have null_H : Leb H = 0%E by rewrite -same_D.
pose E := B `&` (pmap @^-1` H).
have E_B : E `<=` B by move=> x [].
have borel_E : borel_set E.
  apply: (borel_family_binary_intersection (borel_sets_family X) borel_B).
  exact: (continuous_borel_preimage (@euclidean_projection_continuous R n k p) borel_H).
have integral := @menne_3_15_coarea E W dimension open_U integral_V borel_E
  (subset_trans E_B B_U) rectifiable_W meas_HW (fun x hx => projected_W x hx.1).
pose f := partial_function_total (fibre_sum E).
pose g := partial_function_zero_extension 0%E W f.
have zero_integral : is_measure_integral Leb g 0%E.
  apply: (measure_almost_zero_integral measure_L).
  apply: (@measure_null_subset R Y Leb measure_L _ H _ null_H)=> y no_zero.
  case: (pselect (H y))=> // outside_H.
  exfalso; apply: no_zero.
  change (partial_function_graph g y 0%E).
  rewrite /g partial_function_zero_extension_graph.
  case: (pselect (W y))=> Wy.
  - left; split; first exact: Wy.
    have empty_fibre : mapping_fibre pmap E y = set0.
      apply/seteqP; split=> x; last by move=> [].
      by move=> [[_ Hx] equ]; exfalso; apply: outside_H; rewrite -equ.
    change (fibre_sum E y = 0%E).
    by rewrite /menne_natural_fibre_sum empty_fibre nonnegative_sum_empty.
  - by right; split.
have eq_nu := @measure_integral_unique R Y Leb g (nu E) 0%E integral zero_integral.
have zero_mu : mu E = 0%E.
  have h := lower E borel_E E_B.
  have measure_mu := allard_local_weight_is_measure integral_V.1.
  have cpos : (0 < c%:E)%E by rewrite lte_fin.
  move: h; rewrite eq_nu pmule_rle0 // => h.
  by apply/eqP; rewrite eq_le h (measure_nonnegative measure_mu).
apply: (@measure_null_subset R X mu
  (allard_local_weight_is_measure integral_V.1) _ E _ zero_mu).
by move=> x [Bx Dx]; split=> //; exact: D_H _ Dx.
Qed.

End Approximation315Coarea.
