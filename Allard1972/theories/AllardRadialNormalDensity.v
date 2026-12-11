(** Allard (1972), proof of 5.1(1), pp. 444–445.
    The nonnegative integrand B defining the cumulative
    normal term is continuous, including over the origin,
    and gives a Radon density on the Grassmann bundle. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype
  num_normedtype pseudometric_normed_Zmodule normed_module subtype_topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates TensorUP Hom HomInner HomSpaceTopology InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness MetricSubsetBackground MetricProductBackground
  TopologicalProductMaps MeasureUP MeasureDensity RadonMeasureUP SummableRealFunctionUP
  ContinuousRadonDensity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardImageVarifoldMaps
  AllardImageVarifoldConstruction AllardRadialFirstVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardRadialNormalDensity.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation Q := (hom_inner_productP P P (@coordinate_basisP R n)).
Local Notation Y := (inner_metric_space Q).
Local Notation GB := (grassmann_bundle R n k).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation normal_term := (@radial_normal_term R n k).

Lemma allard_radial_normal_term_bounds (z : GB) : 0 <= radial_normal_term z <= N z.1.
Proof.
have tangent_nonnegative : 0 <= radial_tangent_term z.
  by rewrite /radial_tangent_term mulr_ge0 ?invr_ge0 ?inner_norm_nonnegative ?sqr_ge0.
have normal_nonnegative : 0 <= radial_normal_term z.
  by rewrite /radial_normal_term mulr_ge0 ?invr_ge0 ?inner_norm_nonnegative ?sqr_ge0.
apply/andP; split=> //.
rewrite -(allard_radial_tangent_normal_sum z) lerDr.
exact tangent_nonnegative.
Qed.

Local Lemma radius_continuous : continuous (fun z : GB => (N z.1 : R^o)).
Proof.
move=> z.
exact: (continuous_comp (@grassmann_bundle_point_continuous R n k z)
  (@norm_continuous R X z.1)).
Qed.

Local Lemma normal_projection_continuous :
  continuous (fun z : GB => ((Id-(set_val z.2 : H)) z.1 : X)).
Proof.
have plane : continuous (fun z : GB => (set_val z.2 : Y)).
  move=> z.
  exact: (continuous_comp (@grassmann_bundle_plane_continuous R n k z)
    (@metric_subset_inclusion_continuous R Y (orthogonal_projectors R n k) z.2)).
have normal : continuous (fun z : GB => (Id-(set_val z.2 : H) : Y)).
  move=> z.
  apply: (@cvgB R [the pseudoMetricNormedZmodType R of Y]); first exact: cvg_cst.
  exact: plane z.
have pair : continuous (fun z : GB => ((Id-(set_val z.2 : H) : Y), (z.1 : X))).
  apply: topological_pair_continuous; [exact normal | exact: grassmann_bundle_point_continuous].
move=> z.
exact: (continuous_comp (pair z)
  (@hom_evaluation_continuous R E E _ _ P P n _ (@coordinate_basisP R n)
    ((Id-set_val z.2 : Y), (z.1 : X)))).
Qed.

Lemma allard_radial_normal_term_continuous : continuous (normal_term : GB -> R^o).
Proof.
move=> z.
have [zero|nonzero] := eqVneq z.1 0.
- have term_zero : radial_normal_term z = 0 by rewrite /radial_normal_term zero inner_norm0 invr0 mul0r.
  apply/(@cvgrPdist_lt R R^o)=> e ep.
  have radius_limit : (fun w : GB => (N w.1 : R^o)) @ nbhs z --> (N z.1 : R^o).
    exact: (@radius_continuous z).
  rewrite zero inner_norm0 in radius_limit.
  move/(@cvgrPdist_lt R R^o): radius_limit=> /(_ e ep).
  apply: filterS=> w.
  change (`|0-N w.1| < e -> `|radial_normal_term z-radial_normal_term w| < e).
  rewrite term_zero !sub0r !normrN
    (ger0_norm (inner_norm_nonnegative P w.1))
    (ger0_norm (andP (allard_radial_normal_term_bounds w)).1).
  exact: le_lt_trans (andP (allard_radial_normal_term_bounds w)).2.
- have radius_inverse : (fun w : GB => (N w.1)^-1 : R^o) @ nbhs z --> (N z.1)^-1.
    apply: cvgV; first by rewrite inner_norm_eq0.
    exact: (@radius_continuous z).
  have normal_norm := continuous_comp (@normal_projection_continuous z)
    (@norm_continuous R X ((Id-set_val z.2) z.1)).
  change ((fun w : GB => (N w.1)^-1 * (N ((Id-set_val w.2) w.1))^+2 : R^o)
    @ nbhs z --> (N z.1)^-1 * (N ((Id-set_val z.2) z.1))^+2).
  have -> : (fun w : GB => (N w.1)^-1 * (N ((Id-set_val w.2) w.1))^+2 : R^o) =
      (fun w : GB => (N w.1)^-1 * (N ((Id-set_val w.2) w.1) * N ((Id-set_val w.2) w.1)) : R^o)
    by apply: funext=> w; rewrite expr2.
  rewrite expr2.
  exact: (cvgM radius_inverse (cvgM normal_norm normal_norm)).
Qed.

Theorem allard_radial_normal_density (V : set GB -> \bar R) :
  is_varifold V -> is_varifold (measure_with_density V (real_total_integrand normal_term)).
Proof.
move=> [measure_V radon_V].
have nonnegative z : 0 <= radial_normal_term z := (andP (allard_radial_normal_term_bounds z)).1.
split.
- exact: (@measure_with_density_is_measure R GB V measure_V _
    (@continuous_radon_density_nonnegative R GB V measure_V normal_term nonnegative)).
- apply: (@continuous_radon_density_radon R GB V measure_V radon_V normal_term
    allard_radial_normal_term_continuous nonnegative (@grassmann_bundle_closed_layer R n k)
    (@grassmann_bundle_open_layer R n k) (@grassmann_bundle_closed_layer_compact R n k)
    (@grassmann_bundle_open_layer_open R n k)).
  + move=> j z hz; exact: ltW.
  + move=> z hz; have [j _ hj] := @grassmann_bundle_open_layer_cover R n k z hz.
    by exists j => //; exact: ltW.
  + exact: (@grassmann_bundle_open_layer_cover R n k).
Qed.

End AllardRadialNormalDensity.
