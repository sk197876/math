(** Federer (1969), 4.5.15, p. 511. The height is a top
    multivector density and its gradient contracts the same
    ordered unit vector. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology
  num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness InnerProductUP
  CoordinateProjection InnerNormalization FiniteNormMetricCompactness RealMetricBackground
  RealNormUP NormMetric NormMetricContinuity NormMetricScaleContinuity NormBoundedLinearTopology
  Hom NormDifferentialUP FiniteCoordinates ExteriorGrading FiniteExteriorPowers
  Bilinear OneCovectorInterior OneFormIdentification AlternatingPairing
  LaplacianRadialProfile SubgraphProjectedMassBound EuclideanTopCurrentMass
  CurrentCoefficientNorms CurrentDensityUP CurrentSummableDensityLocal
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanDistributionMeasureContext
  MeasureUP MeasureIntegralUP MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic
  MeasurableTotalBasic BorelFunctionBasic RealTotalMeasurabilityProjection MeasurableRealEmbedding
  MeasurableGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic
  SubgraphCriticalLogProfile SubgraphCriticalProfileBounds SubgraphCriticalProfileContinuity
  SubgraphCriticalRadialMeasurability SubgraphCriticalCutoffMeasurable SubgraphCriticalRadialHeight
  SubgraphCriticalRadialIntegral SubgraphCriticalMassIntegrability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalDensityFields.
Variables (R : realType) (h2 : (1+1 : R) != 0) (j : nat).
Local Notation n := j.+2.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation E := (inner_metric_space ip).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation VN a := (@current_vector_mass R h2 n a).
Local Notation hVN a := (@current_vector_mass_real_norm R h2 n a).
Local Notation WT a := (real_norm_metric_space (hVN a)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation k := (@subgraph_critical_log_radius R).
Local Notation d := (@subgraph_critical_log_decay R).
Local Notation G := (@subgraph_critical_gradient R n).
Local Notation L := (real_line_metric R).

(** Source for [subgraph_critical_top_vector]: the unit orientation
    of E^n in Federer 4.1.7, p. 358, used in the example of
    4.5.15, p. 511. *)
Definition subgraph_critical_top_vector : exterior_power X n :=
  e_lambda (@coordinate_basis R n) (ord_tuple n).
Local Notation top := subgraph_critical_top_vector.

(** Source for [subgraph_critical_gradient_contraction]: the
    projected last-coordinate contraction in Federer 4.5.9,
    p. 487, used here to identify the weak derivative in 4.5.15,
    p. 511. Its action is the negative of the boundary. *)
Definition subgraph_critical_gradient_contraction : Hom X (exterior_power X m).
Proof.
apply: (@HomMap R X (exterior_power X m)
  (fun w => positive_one_covector_interior h2 top (one_form (inner_functional w)))).
apply/asboolP=> c v w.
have e : inner_functional (c*:v+w) = c*:inner_functional v+inner_functional w.
  apply: hom_ext=> x.
  change (euclidean_inner_product (c*:v+w) x =
    c*euclidean_inner_product v x+euclidean_inner_product w x).
  by rewrite (bilDl (inner_bilinear ip)) (bilZl (inner_bilinear ip)).
rewrite e one_form_linear.
exact: ((@positive_one_covector_interior_bilinear R h2 X m).2 top c _ _).
Defined.
Local Notation B := subgraph_critical_gradient_contraction.

(** Source for [subgraph_critical_gradient_contraction_mass]: the
    unit top contraction preserves the covector norm, Federer
    1.7.8, p. 34, as used in 4.5.9, p. 487. *)
Lemma subgraph_critical_gradient_contraction_mass (w : X) :
  VN m (B w) = N w.
Proof.
have h := @subgraph_projected_contraction_mass_square R h2 m (inner_functional w).
change ((VN m (B w))^+2 = \sum_i (inner_functional w (@coordinate_basis R n i) : R)^+2) in h.
have e : (VN m (B w))^+2 = (N w)^+2.
  rewrite h (inner_norm_sqr ip) inner_self_coordinates.
  apply: eq_bigr=> i _.
  change ((euclidean_inner_product w (@coordinate_basis R n i))^+2 = (w i)^+2).
  by rewrite euclidean_inner_basis.
have h1 := real_seminorm_nonnegative (hVN m).1 (B w).
have h2' := inner_norm_nonnegative ip w.
apply/eqP; rewrite eq_le; apply/andP; split.
- by rewrite -(ler_sqr h1 h2') e.
- by rewrite -(ler_sqr h2' h1) e.
Qed.

(** Source for [subgraph_critical_height_density_integrable]:
    the compactly supported height represents E^n restricted by f,
    Federer 4.5.15, p. 511, using 4.1.7, pp. 356–358. *)
Lemma subgraph_critical_height_density_integrable (u : X -> R) :
  is_measure_summable Leb (real_total_integrand u) -> (forall x, 0 <= u x) ->
  @is_locally_integrable_current_density R h2 n n Leb (fun x => u x*:top).
Proof.
move=> [z hz] hu.
have hReal := real_total_measurability_projection hLeb hz.1.
have hMeas := @measurable_total_borel_postcomposition R X L (WT n) Leb hLeb
  (fun x => (u x : L)) (fun t => (t*:top : WT n)) hReal
  (continuous_borel_function (@real_norm_metric_scalar_orbit_continuous R
    (exterior_power X n) (VN n) (hVN n) top)).
have e : (fun x => VN n (u x*:top)) = u.
  apply: funext=> x; rewrite (real_seminorm_scale (hVN n).1) (ger0_norm (hu x)).
  by rewrite /top euclidean_top_current_vector_mass_one mulr1.
apply: (@current_summable_density_locally_integrable R h2 n n Leb hLeb
  (@euclidean_distribution_measure_open R n) (fun x => u x*:top) z hMeas).
by rewrite e.
Qed.

(** Source for [subgraph_critical_gradient_cut_density_integrable]:
    the summable gradient contraction of Federer 4.5.15, p. 511,
    including its bounded radial cuts used for the weak action. *)
Lemma subgraph_critical_gradient_cut_density_integrable (a : R) :
  0 <= a -> @is_locally_integrable_current_density R h2 n m Leb
    (fun x => B (if a < N x < k then G x else 0)).
Proof.
move=> ha.
pose W x := B (if a < N x < k then G x else 0).
pose raw (x : X) := (-d (N x)) *: inner_normalize ip x.
have eW : W = (fun x => if a < N x < k then B (raw x) else 0).
  apply: funext=> x; rewrite /W /raw /subgraph_critical_gradient.
  case: ifP=> [/andP [hr hk]|_].
  - by rewrite (le_lt_trans ha hr) hk.
  - by rewrite -hom_as_linearE linear0.
have hId : continuous (fun x : E => (x : real_norm_metric_space hN)).
  apply: (@inner_to_given_norm_continuous R X _ ip N hN 1 ler01).
  by move=> x; rewrite mul1r.
have hBound : norm_bounded_linear N (VN m) B.
  exists 1; split; first exact: ler01.
  by move=> x; rewrite subgraph_critical_gradient_contraction_mass mul1r.
have hB := @norm_bounded_linear_continuous R X (exterior_power X m) N (VN m)
  hN (hVN m) B hBound.
have hR : continuous (fun x : E => (N x : L)) := @subgraph_critical_norm_continuous R n.
have hMeas : is_measure_measurable_function Leb
    (partial_function_total (fun x : X => (W x : WT m))).
  rewrite eW.
  apply: (@subgraph_critical_cutoff_measurable R E (WT m) Leb hLeb
    (@euclidean_borel_measurable R n) (fun x => a < N x < k) (fun x => B (raw x)) 0).
  - exact: subgraph_critical_radial_band_borel hR.
  - move=> x hx.
    have hr := le_lt_trans ha (andP hx).1.
    have hDecay := continuous_comp (hR x) (@subgraph_critical_log_decay_continuous R _ hr).
    have hInv := @continuousV R E (fun y => N y) x (lt0r_neq0 hr) (hR x).
    have hNorm : {for x, continuous (fun y : E => (inner_normalize ip y : E))}.
      change ({for x, continuous (fun y : E => ((N y)^-1 *: y : E))}).
      exact: (continuousZ hInv cvg_id).
    have hRaw : {for x, continuous (fun y : E => (raw y : E))}.
      exact: (continuousZ (cvgN hDecay) hNorm).
    exact: (continuous_comp (continuous_comp hRaw (hId (raw x))) (hB (raw x))).
have hNorm : is_measure_measurable_function Leb (real_total_integrand (fun x => VN m (W x))).
  have hC : continuous (fun w : WT m => (VN m w : L)).
    exact: real_norm_metric_norm_continuous.
  have hReal := @measurable_total_borel_postcomposition R X (WT m) L Leb hLeb
    (fun x => (W x : WT m)) (fun w => (VN m w : L)) hMeas (continuous_borel_function hC).
  have h := @measurable_total_real_embedding R X Leb hLeb _ hReal.
  apply: (measurable_function_graph_equivalent _ h)=> x z.
  rewrite real_total_integrand_graph; reflexivity.
have [b hb] := @subgraph_critical_gradient_summable R j.
have h0 x : 0 <= VN m (W x) := real_seminorm_nonnegative (hVN m).1 _.
have hLe x : VN m (W x) <= N (G x).
  rewrite /W subgraph_critical_gradient_contraction_mass.
  case: ifP=> // _; by rewrite inner_norm0; exact: inner_norm_nonnegative.
have [c [_ hc]] := subgraph_critical_nonnegative_integral_comparison hLeb hNorm h0 hLe hb.
exact: (@current_summable_density_locally_integrable R h2 n m Leb hLeb
  (@euclidean_distribution_measure_open R n) W c hMeas hc).
Qed.
End SubgraphCriticalDensityFields.
