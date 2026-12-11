(** Allard (1972), 4.11, p. 442, on an open domain.
    Test the weak limit in each compact cut with the
    differential of a compactly supported vector field.
    Vanishing total first variation along the sequence
    implies stationarity of the limit. The argument is
    the one used in the proof of Menne (2010), 3.2. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm Hom HomInner EuclideanHomOperator MetricSubsetBackground
  IsotropyGroupTopology MeasureUP MeasureBasic MeasurePushforward MeasureRestriction
  PushforwardMeasurableSets RadonMeasureUP RadonBorelRegularity PartialFunctionUP MeasureIntegralUP
  MeasureIntegralComparison MeasureIntegralGraphEquivalence PartialZeroExtension
  RestrictedIntegralIdentity MeasureFamilySupremum MeasureFamilySupremumUP
  ExtendedRealBoundsUP CompactSupportFunctionUP SummableRealFunctionUP InnerProductUP Bilinear.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardLocalVarifolds AllardLocalVarifoldSimilarity AllardLocalFirstVariation AllardFirstVariation
  AllardFirstVariationFunctional AllardRadialTranslation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalLimits.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation G := (projection_grassmann R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation KL := (@compactly_supported_continuous_functions R L).
Local Notation KB := (@compactly_supported_continuous_functions R GB).
Local Notation cut V C := (@allard_local_base_cut R n k U V C).
Local Notation variation V := (@allard_local_total_first_variation R n k U V).
Local Notation dvi := (@simplified_first_variation_integrand R n k).

Lemma allard_local_compact_preimage (C : set X) :
  compact C -> C `<=` U -> compact (inc @^-1` (pi @^-1` C)).
Proof.
move=> compact_C C_U.
exact: (@set_type_compact_preimage GB (pi @^-1` U) (pi @^-1` C)
  (@grassmann_bundle_point_proper R n k C compact_C) (fun z hz => C_U _ hz)).
Qed.

(** Source for [allard_local_cut_radon_value]: Allard 4.2, p. 434: the part
    of a varifold V in U over a compact C ⊆ U has the integral of V for
    every φ ∈ K(G_k(R^n)) vanishing outside {(x, S) : x ∈ C}. Supporting
    lemma. *)
Lemma allard_local_cut_radon_value (V : set L -> \bar R) (C : set X) (phi : GB -> R) :
  @allard_local_varifold R n k U V -> compact C -> C `<=` U -> KB phi ->
  (forall z, ~ C z.1 -> phi z = 0) ->
  radon_value (cut V C) phi = radon_value V (phi \o inc).
Proof.
move=> is_V compact_C C_U compact_phi off_C.
have [measure_V radon_V] := is_V.
have is_cut := allard_local_base_cut_varifold is_V compact_C C_U.
pose B := pi @^-1` C.
pose M := @allard_local_to_ambient R n k U V.
have cut_restriction : cut V C = measure_restrict M B by [].
have measurable_B : measure_measurable M B.
  apply: pushforward_measurable_from_preimage.
  exact: (@radon_compact_measurable R L V measure_V radon_V _
    (allard_local_compact_preimage compact_C C_U)).
have measure_M : is_measure M := measure_pushforward_is_measure inc measure_V.
have integral := radon_value_integral (varifold_measure is_cut) (varifold_radon is_cut)
  compact_phi.
rewrite cut_restriction in integral.
have extended := (@restricted_integral_zero_extension_iff R GB M measure_M B
  (real_total_integrand phi) _ measurable_B).1 integral.
have whole : is_measure_integral M (real_total_integrand phi)
    (radon_value (cut V C) phi)%:E.
  apply: measure_integral_graph_equivalent extended=> z y.
  rewrite partial_function_zero_extension_graph !real_total_integrand_graph.
  split.
  - case=> [[_ ->] //|[outside ->]].
    by rewrite off_C.
  - move=> <-; case: (pselect (B z))=> inside; [left|right]; split=> //.
    by rewrite off_C.
have injective_inc : injective inc.
  by move=> w w'; exact: allard_metric_subset_eq.
have pulled := (@allard_injective_pushforward_integral R L GB V inc phi _ measure_V
  injective_inc).1 whole.
by rewrite (radon_valueP pulled).
Qed.

Lemma allard_local_test_integrand (C : set X) (g : X -> X) (Dg : X -> Hom X X) :
  compact C -> C `<=` U -> first_variation_admissible (interior C) g Dg ->
  [/\ KB (dvi Dg), forall z, ~ C z.1 -> dvi Dg z = 0 & KL (dvi Dg \o inc)].
Proof.
move=> compact_C C_U [test_g spt_g _].
have K_dvi := @first_variation_integrand_K R n k g Dg test_g.
have off_C (z : GB) : ~ C z.1 -> dvi Dg z = 0.
  move=> outside; rewrite /simplified_first_variation_integrand.
  rewrite (@test_field_differential_support R n g Dg test_g); last first.
    by move=> in_spt; apply: outside; exact: interior_subset (spt_g _ in_spt).
  exact: (bil0l (inner_bilinear (hom_inner_productP _ _ _))).
split=> //; split.
- move=> w; apply: continuous_comp; last exact: K_dvi.1.
  exact: (@metric_subset_inclusion_continuous R GB (pi @^-1` U) w).
- have compact_pre := allard_local_compact_preimage compact_C C_U.
  apply: (real_function_compact_support_in_closed_set compact_pre).
    exact: compact_closed (@metric_hausdorff R L) compact_pre.
  by move=> w outside; exact: off_C.
Qed.

(** Source for [allard_local_limit_stationary]: Allard 4.11, p. 442, for
    varifolds in an open set U, as used in Allard 8.4, p. 471: if
    V_j → V weakly on K(G_k(U)) and ‖δV_j‖(U) ≤ b_j → 0, then V is
    stationary in U. Supporting lemma. *)
Theorem allard_local_limit_stationary (V_ : nat -> set L -> \bar R) (V : set L -> \bar R)
    (b : nat -> R) :
  (forall j, @allard_local_varifold R n k U (V_ j)) -> @allard_local_varifold R n k U V ->
  (forall f, KL f -> (fun j => radon_value (V_ j) f) @ \oo --> radon_value V f) ->
  b @ \oo --> 0 -> (forall j, (variation (V_ j) U <= (b j)%:E)%E) ->
  variation V U = 0%E.
Proof.
move=> is_V_ is_V converges b_zero bounds.
apply/eqP; rewrite eq_le (measure_nonnegative (allard_local_total_first_variation_is_measure is_V)).
rewrite andbT.
apply: (extended_real_supremum_least (measure_family_supremum_specification _ _ _)).
move=> _ [C [[compact_C C_U] ->]].
rewrite /measure_restrict.
have open_C : open (interior C) := open_interior C.
apply: le_trans (total_first_variation_mono _ (fun x (hx : (interior C `&` U) x) => hx.1)) _.
rewrite (total_first_variation_open _ open_C).
apply: ge_ereal_sup=> _ [g [Dg [admissible ->]]].
have [test_g spt_g norm_g] := admissible.
have [K_dvi off_C K_psi] := allard_local_test_integrand compact_C C_U admissible.
rewrite lee_fin /first_variation (allard_local_cut_radon_value is_V compact_C C_U K_dvi off_C).
have upper j : radon_value (V_ j) (dvi Dg \o inc) <= b j.
  have is_cut_j := allard_local_base_cut_varifold (is_V_ j) compact_C C_U.
  rewrite -(allard_local_cut_radon_value (is_V_ j) compact_C C_U K_dvi off_C).
  have bound := first_variation_bound is_cut_j test_g spt_g ltr01 norm_g.
  rewrite mul1e -(total_first_variation_open _ open_C) in bound.
  rewrite -(allard_local_total_first_variationE (is_V_ j) compact_C C_U (@subset_refl _ _))
    in bound.
  have interior_U : interior C `<=` U by move=> x hx; exact: C_U (interior_subset hx).
  have mono := measure_mono (allard_local_total_first_variation_is_measure (is_V_ j))
    interior_U.
  have total := le_trans bound (le_trans mono (bounds j)).
  rewrite lee_fin in total.
  exact: le_trans (ler_norm _) total.
apply: (ler_cvg_to (converges _ K_psi) b_zero).
by apply: filterE=> j; exact: upper.
Qed.

End LocalLimits.
