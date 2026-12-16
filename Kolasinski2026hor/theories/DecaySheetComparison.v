(** Kolasiński, Lemma 9.15. Compare the sum of the actual sheet
    varifolds with the original varifold and account for all
    weight over the good fibres. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric HilbertFormCompactness NormMetric EuclideanRectangularAdjoint
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureCountableClosure MeasureSplit MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureNullModification MeasurePushforward MeasureDensity
  MeasureDensityNullSets MeasureBoundGraphEquivalence MeasureSubsetIntegral PartialZeroExtension
  EuclideanLebesgueDimensions HausdorffMeasure PositiveMetricDensityCarrier
  PartialFunctionUP MetricDensities CountingMeasure NonnegativeSum NonnegativeSumSupport
  CoveringFamilyUP LipschitzUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardRectifiableStructure
  AllardRectifiableSum AllardSetVarifold.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement.
From Menne2012 Require Import Approximation315Function.
From MK2 Require Import Section8LemmaSetting DecaySheetCarrier DecaySheetCanonicalCarrier
  DecaySheetRectifiability DecaySheetFibreMultiplicity DecaySheetUnion DecaySheetVarifoldLift.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetComparison.
Variables (R : realType) (k l Q : nat) (J : countType).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).
Local Notation theta := (@metric_density R (real_norm_metric_space (inner_norm_real_norm (IP n))) k mu).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation projection := (fun z : X n => (p z : X k)).
Variable A : set (X n).
Local Notation X0 := (mk2_8_2_X mu p A Q).
Local Notation G := (A `&` projection @^-1` X0).
Local Notation f := (@menne_3_15_f R k l mu p q A Q).
Local Notation N := (@mk2_9_15_sheet_carrier R k l Q p q X0 f).
Variables (B D : J -> set (X k)) (u : J -> X k -> X l) (Lip : J -> R).
Local Notation chart a := (fun x : X k => ((j x+i (u a x))%R:X n)).
Local Notation F a := (chart a @` D a).
Local Notation W := (fun U : set GB => nonnegative_sum setT (fun a => @set_varifold R n k (F a) U)).
Local Notation count := (@counting_measure R J).

Theorem mk2_9_15_sheet_comparison_on_good_fibres (r : R) (h : \bar R) :
  mk2_8_2_projections T p q -> (0 < Q)%N -> is_rectifiable_varifold V ->
  A `<=` menne_cylinder T (0%R:X n) r h -> mk2_8_2_f_requirement mu p q A f ->
  (forall a, D a `<=` B a /\ Leb (B a `\` D a) = 0%E /\ metric_set_bounded (D a) /\ measure_measurable Leb (D a)) ->
  (forall a, is_metric_lipschitz_bound setT (u a) (Lip a)) ->
  (forall a x, B a x -> X0 x /\ menne_qpoint_support (f x) (u a x)) ->
  (forall x y, X0 x -> count [set a | B a x /\ u a x = y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall U, (W U <= measure_restrict V (pi @^-1` (menne_cylinder T (0%R:X n) r h)) U)%E) /\
    measure_measurable mu G /\ varifold_weight W G = mu G.
Proof.
move=> frame Q0 rect_V contained fits domains lips charts counts.
have measure_H := @hausdorff_measure_is_measure R (X n) k.
have measure_Leb := @euclidean_lebesgue_is_measure R k.
have canonical z := @mk2_9_15_canonical_sheet_carrier R k l Q mu T p q A r h frame Q0 contained fits z.
have raw := @mk2_9_15_sheet_carrier_is_union R k l Q J p q X0 f B u charts counts.
have carrier_in_G : N `<=` G.
  by move=> z Nz; have [Az [Xz _]] := (canonical z).1 Nz.
have subset_N a : F a `<=` N.
  rewrite raw; move=> z [x Dx <-]; exists a=> //; exists x=> //.
  exact: (domains a).1 x Dx.
have subset_G a : F a `<=` G.
  exact: subset_trans (subset_N a) carrier_in_G.
have rect_F a : @is_locally_rectifiable_set R n k (F a).
  have [_ [_ [bounded_D measured_D]]] := domains a.
  have measured_all := measure_measurable_whole measure_Leb.
  have rect := @mk2_9_15_sheet_rectifiable_over R k l T p q (u a) (D a) setT (Lip a)
    frame (lips a) bounded_D measured_D measured_all.
  by move: rect; rewrite preimage_setT setIT.
have fibre_count z (Gz : G z) := @mk2_9_15_sheet_fibre_multiplicity R k l Q J mu T p q A f B D u z
  frame fits counts (fun a => (domains a).1) Gz.1 Gz.2.
have local_count z (Gz : G z) : exists v, partial_function_graph theta z v /\
    (count [set a | F a z] <= v)%E.
  have [v [density [ordered _]]] := fibre_count z Gz.
  by exists v.
have global_count := @mk2_9_15_sheet_count_dominated_almost_everywhere R n k V J (fun a => F a) G
  rect_V subset_G local_count.
have dim : (k <= n)%N by rewrite leq_addr.
have sum_order := @mk2_9_15_sheet_series_dominated R n k V J (fun a => F a) dim rect_V rect_F global_count.
split.
- move=> U.
  pose C := pi @^-1` (menne_cylinder T (0%R:X n) r h).
  have support : W U = W (C `&` U).
    apply: nonnegative_sum_ext=> a _.
    rewrite /set_varifold; congr (H _).
    apply/seteqP; split=> z [Fz [P [at_z yes]]].
    + split; first exact Fz.
      exists P; split; first exact at_z.
      by split; first exact: contained z (subset_G a z Fz).1.
    by split; [exact Fz|exists P; split; last exact yes.2].
  by rewrite support /measure_restrict -/C; exact: sum_order.
pose Z := \bigcup_a (B a `\` D a).
have null_Z := @measure_null_countable_union R (X k) J Leb measure_Leb setT
  (fun a => B a `\` D a) (countableP _) (fun a _ => (domains a).2.1).
have loss := @mk2_9_15_sheet_carrier_above_null R k l Q J T p q X0 f B u Lip Z
  frame lips raw null_Z.
have same_density : measure_almost_everywhere (measure_restrict H N)
    [set z | partial_function_graph theta z (count [set a | F a z])].
  apply: (measure_null_subset measure_H _ loss)=> z [Nz missing].
  have [v [density [_ exact_count]]] := fibre_count z (carrier_in_G z Nz).
  split; first exact Nz.
  apply: contrapT=> outside; apply: missing.
  have complete a : B a (p z) -> D a (p z).
    case: (pselect (D a (p z)))=> [Da|no_D]; first by move=> _.
    by move=> Ba; exfalso; apply: outside; exists a.
  change (partial_function_graph theta z (count [set a | F a z])).
  by rewrite (exact_count complete).
have measured_N : measure_measurable H N.
  pose union := \bigcup_a (F a).
  have sub_union : union `<=` N by move=> x [a _ Fx]; exact: subset_N a x Fx.
  have null_difference := @mk2_9_15_sheet_carrier_null_deficit R k l Q J T p q X0 f B D u Lip
    frame lips raw (fun a => (domains a).2.1).
  have union_identity : N = union `|` (N `\` union).
    apply/seteqP; split=> x.
    - move=> Nx; case: (pselect (union x))=> ux; [by left|by right; split].
    by move=> [ux|[Nx _]]; first exact: sub_union x ux.
  have union_measurable := @measure_measurable_countable_union R (X n) J H measure_H setT
    (fun a => F a) (countableP _) (fun a _ => (rect_F a).1).
  rewrite {1}union_identity.
  exact: (@measure_measurable_union R (X n) H measure_H union (N `\` union)
    union_measurable (measure_null_measurable measure_H null_difference)).
have same_on_N := @mk2_9_15_sheet_series_weight_agrees R n k V J (fun a => F a) N
  rect_V rect_F measured_N same_density.
have zero_on_loss z : (G `\` N) z -> partial_function_graph theta z 0%E.
  move=> [Gz Nz].
  have value := fits (p z) z Gz.2 (conj Gz.1 erefl).
  have absent : menne_multiplicity (f (p z)) (q z : X l) = 0%N.
    case: (pselect (menne_multiplicity (f (p z)) (q z : X l) = 0%N))=> // nonzero.
    have positive : (0 < menne_multiplicity (f (p z)) (q z : X l))%N.
      by rewrite lt0n; apply/eqP.
    exfalso.
    apply: Nz; apply: (canonical z).2; split; first exact Gz.1.
    split; first exact Gz.2.
    exists ((menne_multiplicity (f (p z)) (q z : X l))%:R)%:E; split; first exact value.
    by rewrite lte_fin ltr0n.
  by rewrite absent in value.
have mu_measure := (allard_3_1 rect_V.1).1.
have mu_loss : mu (G `\` N) = 0%E.
  have representation := @allard_3_5_1_b_weight R n k V rect_V.
  have value := congr1 (fun m : set (X n) -> \bar R => m (G `\` N)) representation.
  rewrite value measure_with_density_laws /measure_subset_upper_integral.
  apply: etrans _ (@measure_upper_extended_zero R (X n) H measure_H).
  apply: measure_upper_integral_graph_equivalent=> z v.
  rewrite partial_function_zero_extension_graph.
  case: (pselect ((G `\` N) z))=> is_lost.
  - split.
    + move=> [[_ value_v]|[outside _]].
      * exact: partial_function_single_valued (zero_on_loss z is_lost) value_v.
      by exfalso; exact: outside is_lost.
    move=> v0; change ((0 : \bar R) = v) in v0; subst v.
    by left; split; last exact: zero_on_loss.
  split.
  - move=> [[lost _]|[_ <-]]; last reflexivity.
    by exfalso; exact: is_lost lost.
  move=> v0; change ((0 : \bar R) = v) in v0.
  by right; split.
split.
- have [c [E0 [c_positive rect_E0 _ repr [measure_sum radon_sum]]]] := rectifiable_weight_representation rect_V.
  have measured_N_mu : measure_measurable mu N.
    rewrite {1}repr (rectifiable_sum_measure_with_density c_positive rect_E0 measure_sum radon_sum).
    exact: (@measure_with_density_measurable R (X n) H measure_H
      (@rectifiable_sum_density_function R n c E0) N (@rectifiable_density_nonnegative R n k c E0) measured_N).
  have -> : G = N `|` (G `\` N).
    apply/seteqP; split=> z.
    - move=> Gz; case: (pselect (N z))=> Nz; [by left|by right; split].
    by move=> [Nz|[Gz _]]; first exact: carrier_in_G z Nz.
  exact: (@measure_measurable_union R (X n) mu mu_measure N (G `\` N)
    measured_N_mu (measure_null_measurable mu_measure mu_loss)).
have mu_same : mu G = mu N.
  apply: (measure_null_modification_value mu_measure mu_loss)=> z outside; split.
  - move=> Gz; case: (pselect (N z))=> // missing.
    by exfalso; apply: outside; split.
  exact: carrier_in_G z.
have W_same : varifold_weight W G = varifold_weight W N.
  rewrite /varifold_weight /measure_pushforward.
  apply: nonnegative_sum_ext=> a _.
  change (varifold_weight (@set_varifold R n k (F a)) G = varifold_weight (@set_varifold R n k (F a)) N).
  rewrite !(@set_varifold_weight R n k (F a) (rect_F a)) /measure_restrict.
  congr (H _).
  by apply/seteqP; split=> z [Fz _]; split=> //; [exact: subset_N a z Fz|exact: subset_G a z Fz].
by rewrite W_same mu_same.
Qed.

End DecaySheetComparison.
